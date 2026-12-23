int build_precond_banded(int L, int s, const double* J_in, double k_float, double* A_out) {
    constexpr int D = 22;
    const int n = 2 * s + 1;
    const int N = D * n;
    // Block-pentadiagonal (|r - c| <= 2) with 22x22 blocks => bandwidth kl = ku = 2*D + (D - 1) = 65.
    constexpr int KL = 65;
    constexpr int KU = 65;
    constexpr int LD = 2 * KL + KU + 1; // 196 rows per column in LAPACK-style band storage

    // Precompute scaled J: J_scaled[i, p, a, d] = -0.5*k * J_in[i, p, a, d] + (p==2 && a==d ? 1 : 0)
    const size_t totalJ = size_t(L) * 5 * D * D;
    std::vector<double> Js(totalJ);
    const double scale = -0.5 * k_float;
    
    for (int i = 0; i < L; ++i) {
        const size_t base = size_t(i) * 5 * D * D;
        for (size_t t = 0; t < 5 * D * D; ++t) {
            Js[base + t] = scale * J_in[base + t];
        }
        const size_t diagBase = base + 2 * D * D;
        for (int a = 0; a < D; ++a) {
            Js[diagBase + a * D + a] += 1.0;
        }
    }

    int any_singular = 0;

    
    for (int i = s; i < L-s; ++i) {
        // Band storage in column-major style: ab[col * LD + (KL + KU + row - col)] = MT[row, col]
        // where MT = B^T, i.e., MT[22*c + d, 22*r + a] = Js[(r + i - s) mod L, c - r + 2, a, d]
        std::vector<double> ab(size_t(N) * LD, 0.0);
        std::vector<int> piv(N);

        for (int r = 0; r < n; ++r) {
            int site = (r + i - s) % L;
            if (site < 0) site += L;
            const int c_lo = std::max(0, r - 2);
            const int c_hi = std::min(n - 1, r + 2);
            for (int c = c_lo; c <= c_hi; ++c) {
                const int p = c - r + 2;
                const double* blk = &Js[((size_t(site) * 5 + p) * D) * D];
                for (int a = 0; a < D; ++a) {
                    const int col = r * D + a;
                    double* col_ptr = &ab[size_t(col) * LD];
                    const double* brow = blk + a * D;
                    for (int d = 0; d < D; ++d) {
                        const int row = c * D + d;
                        col_ptr[KL + KU + row - col] = brow[d];
                    }
                }
            }
        }

        // Banded LU factorization with partial pivoting (DGBTRF algorithm)
        bool singular = false;
        for (int j = 0; j < N; ++j) {
            double* colj = &ab[size_t(j) * LD];
            const int max_sub = std::min(KL, N - 1 - j);
            int p_off = 0;
            double p_val = std::abs(colj[KL + KU]);
            for (int t = 1; t <= max_sub; ++t) {
                double v = std::abs(colj[KL + KU + t]);
                if (v > p_val) {
                    p_val = v;
                    p_off = t;
                }
            }
            piv[j] = j + p_off;
            if (p_val == 0.0 || !std::isfinite(p_val)) {
                singular = true;
                break;
            }
            const int j_hi = std::min(N - 1, j + KL + KU);
            if (p_off != 0) {
                for (int k = j; k <= j_hi; ++k) {
                    double* colk = &ab[size_t(k) * LD];
                    std::swap(colk[KL + KU + j - k], colk[KL + KU + j + p_off - k]);
                }
            }
            const double inv_piv = 1.0 / colj[KL + KU];
            for (int t = 1; t <= max_sub; ++t) {
                colj[KL + KU + t] *= inv_piv;
            }
            for (int k = j + 1; k <= j_hi; ++k) {
                double* colk = &ab[size_t(k) * LD];
                const double u_jk = colk[KL + KU + j - k];
                if (u_jk == 0.0) continue;
                for (int t = 1; t <= max_sub; ++t) {
                    colk[KL + KU + j + t - k] -= colj[KL + KU + t] * u_jk;
                }
            }
        }

        if (singular) {
            any_singular = 1;
            continue;
        }

        // Solve MT * X = b for 22 RHS columns (identity at rows 22*s .. 22*s+21)
        // Store X^T into A_out[i, 0..21, 0..N-1]

        std::vector<double> rhs(N*D);
        double* Ai = A_out + size_t(i-s)*D*N;
        for(int m=0;m<D;m++)rhs[(D*s+m)*D+m]=1;
        for(int j=0;j<N;j++){
            if(piv[j]!=j)for(int m=0;m<D;m++)std::swap(rhs[D*j+m],rhs[D*piv[j]+m]);
            if(j<D*s-KL)continue;
            const double *colj=&ab[size_t(j)*LD];
            for(int t=1;t<=std::min(KL,N-1-j);t++){
                double z=colj[KL+KU+t]; if(z==0.)continue;
                for(int m=0;m<D;m++)rhs[D*(j+t)+m]-=z*rhs[D*j+m];
            }
        }
        for(int j=N-1;j>=0;j--){
            const double *colj=&ab[size_t(j)*LD];
            for(int m=0;m<D;m++)rhs[D*j+m]/=colj[KL+KU];
            for(int t=1;t<=std::min(KL+KU,j);t++){
                double z=colj[KL+KU-t]; if(z==0.)continue;
                for(int m=0;m<D;m++)rhs[D*(j-t)+m]-=z*rhs[D*j+m];
            }
        }
        for(int m=0;m<D;m++)for(int j=0;j<N;j++)Ai[m*N+j]=rhs[D*j+m];
    }
    return any_singular;
}
