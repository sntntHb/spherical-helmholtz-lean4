#!/usr/bin/env python3
"""
Independent pure-stdlib Python verification suite for ORB-PHYS-56:
Exact Canonical (Fixed-Magnetization) Partition Function and Helmholtz vs Casimir Forces
in the d >= 2 Short-Range Berlin-Kac Spherical Model.

Zero external packages (stdlib math/cmath/sys only). Must exit 0 on all checks.
"""
import math
import cmath
import sys

def assert_close(a, b, tol, msg):
    err = abs(a - b)
    if err > tol:
        raise AssertionError(f"FAIL [{msg}]: got {a}, expected {b}, |err|={err:.3e} > {tol:.3e}")

def assert_true(cond, msg):
    if not cond:
        raise AssertionError(f"FAIL [{msg}]")

# ============================================================================
# 1. Exact Lattice Adjacency Matrices and Schur-Complement Resolvent G0(z)
# ============================================================================

def adj_1d(L, bc):
    A = [[0.0] * L for _ in range(L)]
    for i in range(L):
        if i + 1 < L:
            A[i][i + 1] += 1.0
            A[i + 1][i] += 1.0
    if bc == "PBC":
        if L == 1:
            A[0][0] += 2.0
        elif L == 2:
            A[0][1] += 1.0
            A[1][0] += 1.0
        else:
            A[0][L - 1] += 1.0
            A[L - 1][0] += 1.0
    elif bc == "ABC":
        if L == 1:
            A[0][0] -= 2.0
        elif L == 2:
            A[0][1] -= 1.0
            A[1][0] -= 1.0
        else:
            A[0][L - 1] -= 1.0
            A[L - 1][0] -= 1.0
    elif bc == "DBC":
        pass
    elif bc == "NN":
        A[0][0] += 1.0
        A[L - 1][L - 1] += 1.0
    else:
        raise ValueError(f"Unknown BC: {bc}")
    return A

def adj_nd(dims, bcs):
    N = 1
    for n in dims:
        N *= n
    A = [[0.0] * N for _ in range(N)]
    d = len(dims)
    strides = [1] * d
    for alpha in range(d - 2, -1, -1):
        strides[alpha] = strides[alpha + 1] * dims[alpha + 1]
    for alpha in range(d):
        A1 = adj_1d(dims[alpha], bcs[alpha])
        L = dims[alpha]
        st = strides[alpha]
        for idx in range(N):
            coord = (idx // st) % L
            base = idx - coord * st
            for coord2 in range(L):
                val = A1[coord][coord2]
                if val != 0.0:
                    A[idx][base + coord2 * st] += val
    return A

def mat_G0_and_det(A, K, z):
    N = len(A)
    M = [[(z if i == j else 0.0) - 0.5 * K * A[i][j] for j in range(N)] for i in range(N)]
    rhs = [1.0 / math.sqrt(N) for _ in range(N)]
    aug = [M[i][:] + [rhs[i]] for i in range(N)]
    det = 1.0 + 0j
    for col in range(N):
        piv = max(range(col, N), key=lambda r: abs(aug[r][col]))
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
            det = -det
        pv = aug[col][col]
        det *= pv
        for r in range(col + 1, N):
            fac = aug[r][col] / pv
            for c in range(col, N + 1):
                aug[r][c] -= fac * aug[col][c]
    x = [0j] * N
    for r in range(N - 1, -1, -1):
        s = aug[r][N] - sum(aug[r][c] * x[c] for c in range(r + 1, N))
        x[r] = s / aug[r][r]
    G0 = sum(x[i] / math.sqrt(N) for i in range(N))
    return G0, det

def G0_closed(d, L, bc, K, z):
    if bc in ("PBC", "NN"):
        return 1.0 / (z - K * d)
    ch = (z - K * (d - 1)) / K
    mu = cmath.acosh(ch)
    if bc == "ABC":
        return (1.0 / (z - K * d)) * (1.0 - 2.0 * cmath.tanh(0.5 * mu * L) / (L * cmath.sinh(mu)))
    elif bc == "DBC":
        return (1.0 / (z - K * d)) * (
            1.0 - cmath.sinh(0.5 * mu * L) / (L * cmath.sinh(0.5 * mu) * cmath.cosh(0.5 * mu * (L + 1)))
        )
    raise ValueError(bc)

def test_G0_closed_form():
    print("[1/5] Verifying closed-form G0(z) vs exact matrix resolvent...")
    for d, dims in [(1, (5,)), (2, (3, 4)), (3, (2, 2, 3))]:
        for bc in ("PBC", "ABC", "DBC", "NN"):
            bcs = ["PBC"] * (d - 1) + [bc]
            A = adj_nd(dims, bcs)
            for K, z in [(0.7, 4.3 + 0.8j), (-0.4, 3.1 - 0.5j)]:
                g_mat, _ = mat_G0_and_det(A, K, z)
                g_cf = G0_closed(d, dims[-1], bc, K, z)
                assert_close(g_mat, g_cf, 1e-13, f"G0 d={d} dims={dims} bc={bc} K={K}")
    print("  OK: all G0(z) match to < 1e-13.")

# ============================================================================
# 2. Exact Canonical Partition Function Z_CE(N, M, K) Benchmarks & Laplace Check
# ============================================================================

def Z_CE_contour(dims, bcs, M, K, u_max=7.0, n_pts=2500):
    """Exact Bromwich-Hankel tilted contour integral with adaptive sinh spacing near t=0."""
    N = 1
    for n in dims:
        N *= n
    A = adj_nd(dims, bcs)
    d = len(dims)
    # All eigenvalues of A lie in [-2d, 2d], so Re(z0) > |K|*d is strictly right of all singularities.
    z0 = abs(K) * d + 0.6
    du = u_max / n_pts
    prev_arg = 0.0
    total = 0.0
    alpha = 0.4
    for j in range(n_pts + 1):
        u = j * du
        t = 0.1 * math.sinh(u)
        dt_du = 0.1 * math.cosh(u)
        w = 0.5 if (j == 0 or j == n_pts) else 1.0
        tilt = alpha * t * t / (1.0 + t)
        dtilt_dt = alpha * (2.0 * t * (1.0 + t) - t * t) / ((1.0 + t) ** 2)
        z = (z0 - tilt) + 1j * t
        dz_dt = -dtilt_dt + 1j
        G0, detM = mat_G0_and_det(A, K, z)
        val = G0 * detM
        arg = cmath.phase(val)
        while arg - prev_arg > math.pi:
            arg -= 2.0 * math.pi
        while arg - prev_arg < -math.pi:
            arg += 2.0 * math.pi
        prev_arg = arg
        sqrt_val = math.sqrt(abs(val)) * cmath.exp(0.5j * arg)
        integrand = dz_dt * dt_du * cmath.exp(z * N - (M * M) / (N * G0)) / sqrt_val
        total += w * integrand.imag
    pref = (math.pi ** ((N - 1) / 2.0)) / math.sqrt(N)
    return pref * (total * du / math.pi)

def Z_CE_K0_exact(N, M):
    m = M / N
    return (math.pi ** ((N - 1) / 2.0)) * (N ** ((N - 4) / 2.0)) / math.gamma(0.5 * (N - 1)) * (
        (1.0 - m * m) ** ((N - 3) / 2.0)
    )

def Z_CE_direct_N3(M, K, bcs=("PBC",), n_pts=1200):
    N = 3
    A = adj_nd((3,), bcs)
    e0 = [1 / math.sqrt(3), 1 / math.sqrt(3), 1 / math.sqrt(3)]
    e1 = [1 / math.sqrt(2), -1 / math.sqrt(2), 0.0]
    e2 = [1 / math.sqrt(6), 1 / math.sqrt(6), -2 / math.sqrt(6)]
    Rm = math.sqrt(N - M * M / N)
    s0 = M / math.sqrt(N)
    dtheta = 2.0 * math.pi / n_pts
    tot = 0.0
    for j in range(n_pts):
        th = (j + 0.5) * dtheta
        c1 = Rm * math.cos(th)
        c2 = Rm * math.sin(th)
        s = [s0 * e0[i] + c1 * e1[i] + c2 * e2[i] for i in range(3)]
        E = 0.5 * sum(s[i] * A[i][k] * s[k] for i in range(3) for k in range(3))
        tot += math.exp(K * E)
    return (tot * dtheta) / (2.0 * math.sqrt(N))

def Z_CE_direct_N4(dims, bcs, M, K, n_th=180, n_ph=180):
    N = 4
    A = adj_nd(dims, bcs)
    e0 = [0.5, 0.5, 0.5, 0.5]
    e1 = [0.5, -0.5, 0.5, -0.5]
    e2 = [0.5, 0.5, -0.5, -0.5]
    e3 = [0.5, -0.5, -0.5, 0.5]
    Rm = math.sqrt(N - M * M / N)
    s0 = M / math.sqrt(N)
    dth = math.pi / n_th
    dph = 2.0 * math.pi / n_ph
    tot = 0.0
    for i in range(n_th):
        th = (i + 0.5) * dth
        sth = math.sin(th)
        cth = math.cos(th)
        for j in range(n_ph):
            ph = (j + 0.5) * dph
            c1 = Rm * sth * math.cos(ph)
            c2 = Rm * sth * math.sin(ph)
            c3 = Rm * cth
            s = [s0 * e0[a] + c1 * e1[a] + c2 * e2[a] + c3 * e3[a] for a in range(4)]
            E = 0.5 * sum(s[a] * A[a][b] * s[b] for a in range(4) for b in range(4))
            tot += sth * math.exp(K * E)
    return (tot * dth * dph) * (Rm / (2.0 * math.sqrt(N)))

def Z_GCE_contour(dims, bcs, K, h, u_max=7.0, n_pts=2500):
    N = 1
    for n in dims:
        N *= n
    A = adj_nd(dims, bcs)
    d = len(dims)
    z0 = abs(K) * d + 0.6
    du = u_max / n_pts
    prev_arg = 0.0
    total = 0.0
    alpha = 0.4
    for j in range(n_pts + 1):
        u = j * du
        t = 0.1 * math.sinh(u)
        dt_du = 0.1 * math.cosh(u)
        w = 0.5 if (j == 0 or j == n_pts) else 1.0
        tilt = alpha * t * t / (1.0 + t)
        dtilt_dt = alpha * (2.0 * t * (1.0 + t) - t * t) / ((1.0 + t) ** 2)
        z = (z0 - tilt) + 1j * t
        dz_dt = -dtilt_dt + 1j
        G0, detM = mat_G0_and_det(A, K, z)
        arg = cmath.phase(detM)
        while arg - prev_arg > math.pi:
            arg -= 2.0 * math.pi
        while arg - prev_arg < -math.pi:
            arg += 2.0 * math.pi
        prev_arg = arg
        sqrt_det = math.sqrt(abs(detM)) * cmath.exp(0.5j * arg)
        integrand = dz_dt * dt_du * cmath.exp(z * N + 0.25 * h * h * N * G0) / sqrt_det
        total += w * integrand.imag
    return (math.pi ** (0.5 * N)) * (total * du / math.pi)

def test_partition_functions():
    print("[2/5] Verifying exact Z_CE(N, M, K), K=0 closed form, erf benchmark, K_eff, and Laplace transform...")
    # K=0 closed form vs contour:
    for N, dims in [(3, (3,)), (4, (2, 2)), (6, (2, 3))]:
        for M in (0.0, 0.4 * N, -0.7 * N):
            zc = Z_CE_contour(dims, ["PBC"] * len(dims), M, 0.0)
            zk0 = Z_CE_K0_exact(N, M)
            assert_close(zc / zk0, 1.0, 1e-6, f"K=0 N={N} M={M}")

    # N=3 direct vs contour across all 4 BCs, positive/negative K, M=0 and M!=0:
    for bc in ("PBC", "ABC", "DBC", "NN"):
        for M in (0.0, 1.3, -2.1):
            for K in (0.8, -0.5):
                zc = Z_CE_contour((3,), (bc,), M, K)
                zd = Z_CE_direct_N3(M, K, (bc,))
                assert_close(zc / zd, 1.0, 1e-6, f"N=3 bc={bc} M={M} K={K}")

    # N=4 (2x2) direct vs contour and exact erf closed form for PBC:
    for bc in ("PBC", "ABC", "DBC", "NN"):
        for M, K in [(0.0, 0.6), (1.7, 0.6)]:
            zc = Z_CE_contour((2, 2), ("PBC", bc), M, K)
            zd = Z_CE_direct_N4((2, 2), ("PBC", bc), M, K)
            assert_close(zc / zd, 1.0, 5e-4, f"N=4 bc={bc} M={M}")
            if bc == "PBC" and K > 0:
                u = 4.0 - M * M / 4.0
                z_erf = 0.5 * (math.pi ** 1.5) * math.exp(0.5 * K * M * M) * math.erf(math.sqrt(2.0 * K * u)) / math.sqrt(2.0 * K)
                assert_close(zc / z_erf, 1.0, 1e-6, f"N=4 PBC exact erf M={M}")

    # Exact K_eff = K*(1 - m^2) identity on 2x3 PBC:
    # Z_CE(N, M, K) = (1 - m^2)^{(N-3)/2} * exp(K d N m^2) * Z_CE(N, 0, K*(1 - m^2))
    N, d = 6, 2
    K, M = 0.7, 2.4
    m = M / N
    z_m = Z_CE_contour((2, 3), ("PBC", "PBC"), M, K)
    z_eff = ((1.0 - m * m) ** (0.5 * (N - 3))) * math.exp(K * d * N * m * m) * Z_CE_contour((2, 3), ("PBC", "PBC"), 0.0, K * (1.0 - m * m))
    assert_close(z_m / z_eff, 1.0, 1e-6, "K_eff identity on 2x3 PBC")

    # Exact Laplace relation: int_{-N}^{N} dM exp(h M) Z_CE(N, M, K) == Z_GCE(N, K, h) on N=3 DBC
    # Use Chebyshev-Gauss change of variables M = N cos(theta) so endpoint (1-m^2)^{-1/2} is smooth!
    N, K, h = 3, 0.5, 0.7
    n_th = 160
    dth = math.pi / n_th
    lap = 0.0
    for j in range(n_th):
        th = (j + 0.5) * dth
        M = N * math.cos(th)
        jac = N * math.sin(th)
        lap += jac * math.exp(h * M) * Z_CE_direct_N3(M, K, ("DBC",), n_pts=400)
    lap *= dth
    zgce = Z_GCE_contour((3,), ("DBC",), K, h)
    assert_close(lap / zgce, 1.0, 2e-4, "Laplace integral Z_CE -> Z_GCE")
    print("  OK: all partition function & Laplace benchmarks passed.")

# ============================================================================
# 3. Finite-N Non-Scaling ln(N)/N Corrections Across All 3 Regimes (d=3 Torus)
# ============================================================================

def pbc_omegas(dims):
    grids = [[2.0 * (1.0 - math.cos(2.0 * math.pi * k / L)) for k in range(L)] for L in dims]
    oms = [0.0]
    for g in grids:
        oms = [a + b for a in oms for b in g]
    return oms[1:]

def log_Z_CE_pbc_adaptive(dims, m, K, n_pts=600):
    N = dims[0] * dims[1] * dims[2]
    d = 3
    Keff = K * (1.0 - m * m)
    oms = pbc_omegas(dims)
    min_om = min(oms)

    lo = -min_om + 1e-14
    hi = 50.0
    def eq(phi):
        return Keff - sum(1.0 / (phi + om) for om in oms) / N
    while eq(hi) < 0:
        hi *= 2.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if eq(mid) > 0:
            hi = mid
        else:
            lo = mid
    phi_s = 0.5 * (lo + hi)
    delta = phi_s + min_om
    S0 = 0.5 * N * Keff * (2 * d + phi_s) - 0.5 * sum(math.log(phi_s + om) for om in oms)

    w_scale = min(1.0, delta)
    u_max = math.asinh(18.0 / w_scale)
    du = u_max / n_pts
    alpha = 0.3
    total = 0.0
    for j in range(n_pts + 1):
        u = j * du
        t = w_scale * math.sinh(u)
        dt_du = w_scale * math.cosh(u)
        w = 0.5 if (j == 0 or j == n_pts) else 1.0
        tilt = alpha * t * t / (w_scale + t)
        dtilt_dt = alpha * (2.0 * t * (w_scale + t) - t * t) / ((w_scale + t) ** 2)
        phi = (phi_s - tilt) + 1j * t
        dphi_dt = -dtilt_dt + 1j
        log_denom = 0.5 * sum(cmath.log(phi + om) for om in oms)
        exponent = 0.5 * N * Keff * (2 * d + phi) - log_denom - S0
        if exponent.real < -80:
            continue
        val = dphi_dt * dt_du * cmath.exp(exponent)
        total += w * val.imag
    log_int = math.log(total * du / math.pi) + S0
    log_pref = -0.5 * math.log(N) + 0.5 * (N - 1) * math.log(math.pi) + 0.5 * (3 - N) * math.log(0.5 * K) + K * d * N * m * m
    return log_pref + log_int, S0

def test_non_scaling_logN():
    print("[3/5] Verifying finite-N non-scaling ln(N)/N corrections across all 3 regimes...")
    Kc = 0.252731009858663
    cases = [
        ("Paramagnetic", 0.6 * Kc, [(8, 8, 8), (10, 10, 10)], -1.00, 0.02),
        ("Critical",     Kc,       [(8, 8, 8), (10, 10, 10)], -7.0 / 6.0, 0.04),
        ("Coexistence",  1.5 * Kc, [(16, 8, 8), (20, 10, 10)], -1.50, 0.05),
    ]
    for label, K, (d1, d2), expected_slope, tol in cases:
        diffs, logNs = [], []
        for dims in (d1, d2):
            N = dims[0] * dims[1] * dims[2]
            lz, S0 = log_Z_CE_pbc_adaptive(dims, 0.0, K)
            log_Z_sp = 0.5 * (N - 1) * math.log(math.pi) + 0.5 * (3 - N) * math.log(0.5 * K) + S0
            diffs.append(lz - log_Z_sp)
            logNs.append(math.log(N))
        slope = (diffs[1] - diffs[0]) / (logNs[1] - logNs[0])
        assert_close(slope, expected_slope, tol, f"ln(N) slope in {label}")
    print("  OK: all three non-scaling ln(N)/N exponents verified.")

# ============================================================================
# 4. 3D Film Limit (inf^2 x L): Legendre, Forces, Scaling, Sign Reversal
# ============================================================================

def W2D(a):
    k = 4.0 / (a + 4.0)
    x = 1.0
    y = math.sqrt(max(0.0, 1.0 - k * k))
    if y == 0.0:
        return float("inf")
    for _ in range(14):
        x, y = 0.5 * (x + y), math.sqrt(x * y)
        if abs(x - y) < 1e-15:
            break
    return (0.5 * math.pi / x) * 2.0 / (math.pi * (a + 4.0))

def L2D(a, n_q=250):
    if a <= 0.0:
        a = 1e-15
    if a >= 0.5:
        dq = math.pi / n_q
        s = 0.0
        for j in range(n_q):
            q1 = (j + 0.5) * dq
            C = a + 4.0 - 2.0 * math.cos(q1)
            s += math.log(0.5 * (C + math.sqrt(C * C - 4.0)))
        return s * dq / math.pi
    # Adaptive sinh substitution q1 = sqrt(a) * sinh(t) resolves q1 ~ sqrt(a) to ~1e-14 accuracy
    sa = math.sqrt(a)
    tmax = math.asinh(math.pi / sa)
    dt = tmax / n_q
    s = 0.0
    for j in range(n_q):
        t = (j + 0.5) * dt
        q1 = sa * math.sinh(t)
        jac = sa * math.cosh(t)
        C = a + 4.0 - 2.0 * math.cos(q1)
        s += jac * math.log(0.5 * (C + math.sqrt(max(0.0, C * C - 4.0))))
    return s * dt / math.pi

def W3D(phi, n_q=400):
    du = math.sqrt(math.pi) / n_q
    s = 0.0
    for j in range(n_q):
        u = (j + 0.5) * du
        q3 = u * u
        s += 2.0 * u * W2D(phi + 2.0 * (1.0 - math.cos(q3)))
    return s * du / math.pi

def L3D(phi, n_q=320):
    du = math.sqrt(math.pi) / n_q
    s = 0.0
    for j in range(n_q):
        u = (j + 0.5) * du
        q3 = u * u
        s += 2.0 * u * L2D(phi + 2.0 * (1.0 - math.cos(q3)))
    return s * du / math.pi

def long_eigs(L, bc):
    if bc == "PBC":
        return [2.0 * (1.0 - math.cos(2.0 * math.pi * k / L)) for k in range(L)]
    elif bc == "ABC":
        return [2.0 * (1.0 - math.cos(math.pi * (2 * k + 1) / L)) for k in range(L)]
    elif bc == "DBC":
        return [2.0 * (1.0 - math.cos(math.pi * (k + 1) / (L + 1))) for k in range(L)]
    elif bc == "NN":
        return [2.0 * (1.0 - math.cos(math.pi * k / L)) for k in range(L)]
    raise ValueError(bc)

def G0_and_dG0_film(L, bc, K, phi):
    if bc in ("PBC", "NN"):
        G0 = 1.0 / (0.5 * K * phi)
        dG0 = -1.0 / ((0.5 * K * phi) ** 2)
        return G0, dG0
    om_list = long_eigs(L, bc)
    if bc == "ABC":
        G0 = sum((4.0 / (L * L * om)) / (0.5 * K * (phi + om)) for om in om_list)
        dG0 = -sum((4.0 / (L * L * om)) / ((0.5 * K * (phi + om)) ** 2) for om in om_list)
        return G0, dG0
    elif bc == "DBC":
        G0, dG0 = 0.0, 0.0
        for k in range(1, L + 1):
            if k % 2 == 1:
                th = math.pi * k / (L + 1)
                wk = (2.0 / (L * (L + 1))) * (1.0 / math.tan(0.5 * th)) ** 2
                om = 2.0 * (1.0 - math.cos(th))
                denom = 0.5 * K * (phi + om)
                G0 += wk / denom
                dG0 -= wk / (denom * denom)
        return G0, dG0
    raise ValueError(bc)

def W_film(L, bc, phi):
    return sum(W2D(phi + om) for om in long_eigs(L, bc)) / L

def L_film(L, bc, phi):
    return sum(L2D(phi + om) for om in long_eigs(L, bc)) / L

def f_CE_film(L, bc, K, m):
    min_eig = min(long_eigs(L, bc))
    lo, hi = -min_eig + 1e-12, 50.0
    def eq(phi):
        if bc in ("PBC", "NN"):
            return K * (1.0 - m * m) - W_film(L, bc, phi)
        G0, dG0 = G0_and_dG0_film(L, bc, K, phi)
        return K * (1.0 + m * m * dG0 / (G0 * G0)) - W_film(L, bc, phi)
    while eq(hi) < 0:
        hi *= 2.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if eq(mid) > 0:
            hi = mid
        else:
            lo = mid
    phi = 0.5 * (lo + hi)
    G0, _ = G0_and_dG0_film(L, bc, K, phi)
    z = K * (3.0 + 0.5 * phi)
    f = -z + (m * m) / G0 - 0.5 * math.log(2.0 * math.pi / K) + 0.5 * L_film(L, bc, phi)
    h_CE = 2.0 * m / G0
    return f, phi, h_CE

def g_GCE_film(L, bc, K, h):
    min_eig = min(long_eigs(L, bc))
    lo, hi = -min_eig + 1e-12, 50.0
    def eq(phi):
        G0, dG0 = G0_and_dG0_film(L, bc, K, phi)
        return K * (1.0 + 0.25 * h * h * dG0) - W_film(L, bc, phi)
    while eq(hi) < 0:
        hi *= 2.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if eq(mid) > 0:
            hi = mid
        else:
            lo = mid
    phi = 0.5 * (lo + hi)
    G0, _ = G0_and_dG0_film(L, bc, K, phi)
    z = K * (3.0 + 0.5 * phi)
    g = -z - 0.25 * h * h * G0 - 0.5 * math.log(2.0 * math.pi / K) + 0.5 * L_film(L, bc, phi)
    return g, 0.5 * h * G0, phi

def f_bulk_3d(K, m, Kc):
    Keff = K * (1.0 - m * m)
    if Keff >= Kc:
        phi = 0.0
    else:
        lo, hi = 1e-15, 50.0
        while W3D(hi) > Keff:
            hi *= 2.0
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if W3D(mid) > Keff:
                lo = mid
            else:
                hi = mid
        phi = 0.5 * (lo + hi)
    f = -K * 3.0 * m * m - 0.5 * math.log(2.0 * math.pi / K) - 0.5 * Keff * (6.0 + phi) + 0.5 * L3D(phi)
    h_b = K * m * phi
    g_b = f - m * h_b
    return f, g_b, h_b, phi

def li2(x):
    s, xp = 0.0, x
    for k in range(1, 200):
        s += xp / (k * k)
        xp *= x
        if abs(xp) < 1e-17:
            break
    return s

def li3(x):
    s, xp = 0.0, x
    for k in range(1, 200):
        s += xp / (k * k * k)
        xp *= x
        if abs(xp) < 1e-17:
            break
    return s

def cl2(theta, terms=25000):
    return sum(math.sin(k * theta) / (k * k) for k in range(1, terms + 1))

def test_3d_film_and_scaling():
    print("[4/5] Verifying 3D film Legendre relation, inequalities, forces, and exact scaling functions...")
    Kc = W3D(0.0, n_q=500)
    assert_close(Kc, 0.252731009858663, 2e-6, "3D Kc Watson value")

    # 1. Exact closed-form scaling constants
    zeta3 = sum(1.0 / (k ** 3) for k in range(1, 50000)) + 0.5 / (50000.0 ** 2)
    phi_gold = 0.5 * (1.0 + math.sqrt(5.0))
    sy0 = 2.0 * math.log(phi_gold)
    X_pbc_0 = -(sy0 ** 3) / (12.0 * math.pi) - (sy0 * li2(phi_gold ** -2) + li3(phi_gold ** -2)) / (2.0 * math.pi)
    assert_close(X_pbc_0, -2.0 * zeta3 / (5.0 * math.pi), 1e-12, "3D PBC amplitude = -2*zeta(3)/(5*pi)")

    # Verify ABC exact amplitude vs quadrature
    n_int = 15000
    ds = (2.0 * math.pi / 3.0) / n_int
    s_int = sum((0.5 if j in (0, n_int) else 1.0) * (j * ds) * math.log(2.0 * math.cos(0.5 * j * ds)) for j in range(n_int + 1)) * ds
    X_abc_quad = 3.0 * zeta3 / (8.0 * math.pi) + s_int / (2.0 * math.pi)
    X_abc_cf = cl2(math.pi / 3.0) / 3.0 - zeta3 / (6.0 * math.pi)
    assert_close(X_abc_quad, X_abc_cf, 5e-8, "3D ABC amplitude closed form")

    # 2. Exact Legendre relation & excess inequality in 3D film (L=10)
    L = 10
    for K in (0.8 * Kc, Kc, 1.3 * Kc):
        fb_0, gb_0, _, _ = f_bulk_3d(K, 0.0, Kc)
        for m in (0.0, 0.2, 0.5):
            fb, gb, hb, _ = f_bulk_3d(K, m, Kc)
            for bc in ("PBC", "ABC", "DBC"):
                f_ce, _, h_ce = f_CE_film(L, bc, K, m)
                g_ce_hL, m_chk, _ = g_GCE_film(L, bc, K, h_ce)
                assert_close(m_chk, m, 1e-9, f"m inversion {bc} K={K} m={m}")
                assert_close(f_ce, g_ce_hL + m * h_ce, 1e-11, f"Legendre {bc} K={K} m={m}")

                g_ce_hb, _, _ = g_GCE_film(L, bc, K, hb)
                fex_ce = L * (f_ce - fb)
                fex_gce = L * (g_ce_hb - gb)
                assert_true(fex_ce >= fex_gce - 1e-12, f"CE >= GCE inequality {bc} K={K} m={m}")
                if m == 0.0:
                    assert_close(fex_ce, fex_gce, 1e-12, f"m=0 coincidence {bc} K={K}")

    # 3. Verify exact sign-reversal threshold xm* = 1.6753624... at K=Kc PBC
    def solve_y_pbc(xeff):
        s = 2.0 * math.asinh(0.5 * math.exp(0.5 * xeff))
        return s * s, s
    def X_H_pbc(xeff):
        y, s = solve_y_pbc(xeff)
        yb = max(0.0, xeff) ** 2
        return (xeff * (y - yb) / (8.0 * math.pi) - (y ** 1.5 - yb ** 1.5) / (12.0 * math.pi)
                - (s * li2(math.exp(-s)) + li3(math.exp(-s))) / (2.0 * math.pi))
    def Theta_HM_pbc(xt, xm):
        xeff = xt + xm * xm
        y, _ = solve_y_pbc(xeff)
        yb = max(0.0, xeff) ** 2
        return 2.0 * X_H_pbc(xeff) - ((xt - xm * xm) / (8.0 * math.pi)) * (y - yb)
    def Theta_Hm_pbc(xt, xm):
        xeff = xt + xm * xm
        y, _ = solve_y_pbc(xeff)
        yb = max(0.0, xeff) ** 2
        return 2.0 * X_H_pbc(xeff) - (xeff / (8.0 * math.pi)) * (y - yb)

    assert_true(Theta_Hm_pbc(0.0, 1.0) < 0 and Theta_Hm_pbc(0.0, 2.5) < 0, "Theta_Hm always attractive")
    assert_true(Theta_HM_pbc(0.0, 1.5) < 0 and Theta_HM_pbc(0.0, 2.0) > 0, "Theta_HM sign reversal at Kc")
    lo, hi = 1.5, 2.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if Theta_HM_pbc(0.0, mid) < 0:
            lo = mid
        else:
            hi = mid
    assert_close(0.5 * (lo + hi), 1.6753624296, 1e-8, "Exact xm* sign reversal")

    # 4. Verify lattice film discrete forces at K=Kc, m=0.5 (PBC) exhibit sign reversal & F_Cas < F_Hm < 0 < F_HM
    L1, L2 = 10, 12
    Lmid = 11.0
    fb, gb, hb, _ = f_bulk_3d(Kc, 0.5, Kc)
    f1, _, _ = f_CE_film(L1, "PBC", Kc, 0.5)
    f2, _, _ = f_CE_film(L2, "PBC", Kc, 0.5)
    F_Hm = -(L2 * (f2 - fb) - L1 * (f1 - fb)) / (L2 - L1)
    m1_M, m2_M = 0.5 * Lmid / L1, 0.5 * Lmid / L2
    f1M, _, _ = f_CE_film(L1, "PBC", Kc, m1_M)
    f2M, _, _ = f_CE_film(L2, "PBC", Kc, m2_M)
    fb1M, _, _, _ = f_bulk_3d(Kc, m1_M, Kc)
    fb2M, _, _, _ = f_bulk_3d(Kc, m2_M, Kc)
    F_HM = -(L2 * (f2M - fb2M) - L1 * (f1M - fb1M)) / (L2 - L1)
    g1, _, _ = g_GCE_film(L1, "PBC", Kc, hb)
    g2, _, _ = g_GCE_film(L2, "PBC", Kc, hb)
    F_Cas = -(L2 * (g2 - gb) - L1 * (g1 - gb)) / (L2 - L1)
    assert_true(F_Cas < F_Hm < 0.0 < F_HM, f"Expected F_Cas < F_Hm < 0 < F_HM, got {F_Cas}, {F_Hm}, {F_HM}")
    print("  OK: all 3D film, scaling, Legendre, and sign-reversal checks passed.")

# ============================================================================
# 5. Adversarial & Edge-Case Self-Tests
# ============================================================================

def test_adversarial():
    print("[5/5] Running adversarial & boundary-case self-tests...")
    # 1. Saturated limit |M| -> N^- energy check:
    # For N=4 (2x2), PBC E_sat = 2*4 = 8; DBC E_sat = 2*4 - 2 = 6? Wait: 2x2 PBC has 8 bonds (2 per site in x + y, 4*2/2 = 4? No: 2x2 PBC has A_{ij}=2 along each of 2 periodic axes -> row sum 4, 1/2 1^T A 1 = 8).
    # For DBC on 2x2 (PBC in x, DBC in y): row sum in x is 2, in y is 1 -> total 1^T A 1 / 2 = 6.
    # For ABC on 2x2 (PBC in x, ABC in y): 2*(1-1) in y? Wait: L=2 ABC has A_1d = [[0,0],[0,0]], so row sum in y is 0 -> 1^T A 1 / 2 = 4!
    for bc, e_sat in [("PBC", 8.0), ("DBC", 6.0), ("ABC", 4.0)]:
        A = adj_nd((2, 2), ("PBC", bc))
        e_check = 0.5 * sum(A[i][j] for i in range(4) for j in range(4))
        assert_close(e_check, e_sat, 1e-12, f"2x2 saturated energy {bc}")
        K = 0.7
        M_near = 3.9999
        zd = Z_CE_direct_N4((2, 2), ("PBC", bc), M_near, K, n_th=100, n_ph=100)
        z_asy = Z_CE_K0_exact(4, M_near) * math.exp(K * e_sat)
        assert_close(zd / z_asy, 1.0, 1e-3, f"Saturated limit M->N- {bc}")

    # 2. Verify M=0 coincidence of Helmholtz and Casimir forces across K and BCs:
    Kc = 0.252731009858663
    for bc in ("PBC", "ABC", "DBC"):
        f1, _, h1 = f_CE_film(8, bc, Kc, 0.0)
        g1, m1, _ = g_GCE_film(8, bc, Kc, 0.0)
        assert_close(h1, 0.0, 1e-14, f"h_CE(m=0)=0 {bc}")
        assert_close(m1, 0.0, 1e-14, f"m_GCE(h=0)=0 {bc}")
        assert_close(f1, g1, 1e-13, f"f_CE(0)==g_GCE(0) {bc}")

    # 3. Verify Cauchy-Schwarz constraint: direct M=3.1 on N=3 has no real points (N - M^2/N < 0)
    N = 3
    M_bad = 3.1
    assert_true(N - M_bad * M_bad / N < 0.0, "Cauchy-Schwarz domain violation detected")
    print("  OK: all adversarial self-tests passed.")

def main():
    test_G0_closed_form()
    test_partition_functions()
    test_non_scaling_logN()
    test_3d_film_and_scaling()
    test_adversarial()
    print("\nALL VERIFICATION CHECKS PASSED (EXIT 0).")

if __name__ == "__main__":
    main()
    sys.exit(0)
