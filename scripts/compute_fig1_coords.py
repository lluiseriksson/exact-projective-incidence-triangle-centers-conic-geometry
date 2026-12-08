"""Strictly isolated 35-digit mpmath Figure 1 coordinate generator for:
Exact Projective Incidence, Triangle Centers, and Conic Geometry.

Outputs verbatim TikZ/pgfplots coordinate lists for:
  Panel A: Blundon-Gerretsen fundamental triangle feasibility lens s/r vs R/r in [2.0, 6.0]:
           Gerretsen upper sqrt(4*x^2 + 4*x + 3), Blundon exact upper & lower branches,
           and Gerretsen lower sqrt(16*x - 5), pinching at the equilateral cusp (2, 3*sqrt(3)).
  Panel B: Normalized triangle-center invariants along isosceles triangles of circumradius R=1
           and apex angle theta in [10, 150] degrees:
           Feuerbach distance 2*NI/R = 1 - 2*r/R, Euler distance OI/R = sqrt(1 - 2*r/R),
           Brocard ratio omega/30deg, and outer Torricelli chord L/(3*R) (coinciding with the
           Fermat-Torricelli minimal distance sum for theta <= 120 deg).
"""
from __future__ import annotations

import mpmath as mp

mp.mp.dps = 35


def fmt_zero_clean(val: mp.mpf, digits: int = 6) -> str:
    if abs(val) < mp.mpf("1e-25"):
        return "0.0"
    return mp.nstr(val, digits)


def blundon_bounds(x: mp.mpf) -> tuple[mp.mpf, mp.mpf]:
    """Exact Blundon (1965) upper & lower bounds for s/r given x = R/r >= 2.
    For x >= 2: s^2/r^2 in [2*x^2 + 10*x - 1 - 2*(x-2)*sqrt(x^2-2*x),
                            2*x^2 + 10*x - 1 + 2*(x-2)*sqrt(x^2-2*x)].
    """
    rad = mp.sqrt(max(mp.mpf(0), x * (x - 2)))
    center = 2 * x**2 + 10 * x - 1
    delta = 2 * (x - 2) * rad
    s_lo = mp.sqrt(max(mp.mpf(0), center - delta))
    s_hi = mp.sqrt(center + delta)
    return s_lo, s_hi


def main() -> None:
    print("=== PANEL A: BLUNDON-GERRETSEN FEASIBILITY LENS (x = R/r in [2, 6]) ===")
    xs = [mp.mpf(2) + mp.mpf(k) / 5 for k in range(21)]  # 2.0, 2.2, ..., 6.0
    g_hi_pts, b_hi_pts, b_lo_pts, g_lo_pts = [], [], [], []
    for x in xs:
        xs_s = fmt_zero_clean(x, 6)
        g_hi = mp.sqrt(4 * x**2 + 4 * x + 3)
        g_lo = mp.sqrt(16 * x - 5)
        b_lo, b_hi = blundon_bounds(x)
        g_hi_pts.append(f"({xs_s},{fmt_zero_clean(g_hi, 6)})")
        b_hi_pts.append(f"({xs_s},{fmt_zero_clean(b_hi, 6)})")
        b_lo_pts.append(f"({xs_s},{fmt_zero_clean(b_lo, 6)})")
        g_lo_pts.append(f"({xs_s},{fmt_zero_clean(g_lo, 6)})")
    print("gerretsen_upper:", " ".join(g_hi_pts))
    print("blundon_upper:", " ".join(b_hi_pts))
    print("blundon_lower:", " ".join(b_lo_pts))
    print("gerretsen_lower:", " ".join(g_lo_pts))
    print(f"equilateral_cusp: (2, {fmt_zero_clean(3 * mp.sqrt(3), 8)})")

    print("\n=== PANEL B: ISOSCELES TRIANGLE INVARIANTS (apex theta in [10, 150] deg, R=1) ===")
    # Unit circumradius R = 1, apex A = theta, base angles B = C = (pi - theta)/2:
    # Sides: a = 2*sin(theta), b = c = 2*sin((pi - theta)/2) = 2*cos(theta/2)
    # Area: Delta = (1/2)*b*c*sin(theta) = 2*cos^2(theta/2)*sin(theta)
    # Inradius: r = Delta / s, Feuerbach gap 2*NI/R = 1 - 2*r, Euler OI/R = sqrt(1 - 2*r)
    # Brocard cot(omega) = (a^2 + 2*b^2)/(4*Delta), ratio = omega / (pi/6)
    # Outer Torricelli chord L/(3R) = sqrt((a^2 + 2*b^2)/2 + 2*sqrt(3)*Delta) / 3
    # (coincides with min_P(PA+PB+PC)/(3R) for theta <= 120 deg; for theta > 120 deg, min is 2*b/(3R) at A)
    thetas = [10 + 5 * k for k in range(29)]  # 10, 15, ..., 150 degrees
    fe_pts, oi_pts, br_pts, ft_pts = [], [], [], []
    for deg in thetas:
        th = mp.mpf(deg) * mp.pi / 180
        a = 2 * mp.sin(th)
        b = 2 * mp.cos(th / 2)
        s = (a + 2 * b) / 2
        area = (b**2) * mp.sin(th) / 2
        r = area / s
        fe_gap = 1 - 2 * r
        oi_dist = mp.sqrt(max(mp.mpf(0), fe_gap))
        cot_w = (a**2 + 2 * b**2) / (4 * area)
        omega_ratio = mp.acot(cot_w) / (mp.pi / 6)
        L_ft = mp.sqrt((a**2 + 2 * b**2) / 2 + 2 * mp.sqrt(3) * area) / 3
        fe_pts.append(f"({deg},{fmt_zero_clean(fe_gap, 6)})")
        oi_pts.append(f"({deg},{fmt_zero_clean(oi_dist, 6)})")
        br_pts.append(f"({deg},{fmt_zero_clean(omega_ratio, 6)})")
        ft_pts.append(f"({deg},{fmt_zero_clean(L_ft, 6)})")
    print("feuerbach_gap_2NI_R:", " ".join(fe_pts))
    print("euler_OI_R:", " ".join(oi_pts))
    print("brocard_omega_ratio:", " ".join(br_pts))
    print("fermat_L_over_3R:", " ".join(ft_pts))


if __name__ == "__main__":
    main()
