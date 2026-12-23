module
import all Lean.Shell

/- Use the exit-on-panic switch of the pinned Lean 4.31.0 runtime.
This internal interface is confined to the native command-line entry point. -/
public def EMKG.enablePanicExit : BaseIO Unit :=
  Lean.Internal.setExitOnPanic true
