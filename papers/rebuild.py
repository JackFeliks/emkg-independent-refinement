"""Rebuild both papers in scratch directories and compare the PDF bytes."""

import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def checked_files(directory, manifest):
    """Accept only flat, regular inputs whose bytes match the source inventory."""
    files = []
    for line in (directory / manifest).read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        path = directory / name
        if name != path.name or path in files or path.is_symlink() or not path.is_file():
            raise ValueError(f"Invalid manifest entry {name!r}")
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"Unexpected digest for {path}")
        files.append(path)
    return files


def rebuild(label, pdf, scratch, image):
    work = scratch / label
    work.mkdir()
    for path in checked_files(ROOT / "latex" / label, "SHA256SUMS"):
        shutil.copyfile(path, work / path.name)
    cmd = ["sh", "build.sh"]
    if image:
        cmd = ["docker", "run", "--rm", "--pull=never", "--network=none",
               "--read-only", "--tmpfs", "/tmp", "--mount",
               f"type=bind,source={work},target=/work", "-w", "/work", image] + cmd
    print(f"Building paper {label}", flush=True)
    subprocess.run(cmd, cwd=work, check=True)
    output = scratch / pdf.name
    shutil.copyfile(work / "main.pdf", output)
    data = output.read_bytes()
    matches = data == pdf.read_bytes()
    print("MATCH" if matches else "DIFFERENT", hashlib.sha256(data).hexdigest(),
          output.name, flush=True)
    return matches


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--docker-image", help="use a locally installed TeX image with /work")
    parser.add_argument("--keep", type=Path, help="retain PDFs and logs in this new directory")
    args = parser.parse_args()
    pdfs = checked_files(ROOT, "PDF.sha256")
    if len(pdfs) != 2 or not all(p.name.startswith(f"Feliks-EMKG-{label}-")
                                 for label, p in zip("AB", pdfs)):
        parser.error("Expected the two PDF names in A, B order")
    with tempfile.TemporaryDirectory(prefix="emkg-papers-") as temp:
        scratch = Path(temp).resolve()
        if args.keep:
            args.keep.mkdir()
            scratch = args.keep.resolve()
            print(f"Keeping outputs in {scratch}", flush=True)
        matches = [rebuild(label, pdf, scratch, args.docker_image)
                   for label, pdf in zip("AB", pdfs)]
        if not all(matches):
            raise SystemExit("PDF mismatch. See papers/README.md for the TeX environment.")


if __name__ == "__main__":
    main()
