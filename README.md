# Exact Projective Incidence, Triangle Centers, and Conic Geometry

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Date:** December 8, 2026  
**License:** Code & Lean proofs under `MIT`; Manuscript under `CC-BY-4.0`.

## Overview

A unified division-free polynomial, Gaussian-integer ($\mathbb{Z}[i]$), Eisenstein-integer ($\mathbb{Z}[\omega]$), and homogeneous projective formalization of **26 classical theorems** across five pillars of projective, conic, and triangle geometry — machine-checked standalone in **zero-Mathlib Lean 4.36.0** (`-DwarningAsError=true`, `0 sorry`, core axioms `[propext, Classical.choice, Quot.sound]` only) and cross-verified by a strict **AST-audited zero-float & zero-division SymPy/`pytest` suite**:

1. **Projective Incidence, Harmonic Bundles, and Classical Hexagrams (Theorems 1–6):** Ceva–Menelaus barycentric concurrence/collinearity & harmonic duality, Pappus Hexagon Theorem, Desargues Perspective Triangles Theorem, Pascal Mystic Hexagram on $X^2+Y^2=Z^2$, Brianchon Dual Hexagram, $\mathrm{GL}_2(\mathbb{Z})$ cross-ratio invariance, harmonic conjugates, and La Hire pole–polar reciprocity.
2. **Euler Line, Nine-Point Circle, Feuerbach Tangency, and Triangle Inequalities (Theorems 7–11):** Sylvester's $\|O-H\|^2 = 9R^2 - (a^2+b^2+c^2)$, all 9 points on the nine-point circle (including cleared altitude feet), **Pythagorean-Triple Feuerbach Tangency** ($8DN_x = Q_e^2 - P_e^2$, $8DN_y = 2P_e Q_e$, $R_4 - 8D = -(P_e^2 + Q_e^2)$ plus all three excircles & Euler $OI^2 = R^2 - 2Rr$), Gergonne–Nagel–Spieker collinearity & isotomic conjugacy, and Euler–Gerretsen–Blundon triangle inequalities (decomposing Gerretsen's lower/upper gaps directly into $\mathrm{Schur}_3(u,v,w)$ and $\mathrm{Disc}_{\mathrm{Blundon}} + 4\,\mathrm{Schur}_3(vw,wu,uv)$).
3. **Lemoine Symmedian, Brocard Geometry, Steiner–Marden Ellipses, and Kiepert Hyperbola (Theorems 12–16):** Lemoine $L^2$ distance minimizer, Brocard–Weitzenböck sharp SOS $\cot^2\omega \ge 3$ ($\omega \le 30^\circ$), Steiner circumellipse/inellipse $-1/2$-homothety & Marden–Siebeck optical-reflection identity $4P'(m_{12}) = -(z_1 - z_2)^2$, isogonal & isotomic involutions ($O \leftrightarrow H$, circumcircle $\leftrightarrow \ell_\infty$), and the one-parameter Kiepert rectangular hyperbola.
4. **Connes–Morley Trisector, Napoleon, Fermat–Torricelli, Viviani, and Van Aubel–Thébault (Theorems 17–21):** Alain Connes's (1998) pure algebraic ring proof of Morley's Trisector Theorem in $\mathbb{Z}[\omega]$, Napoleon outer/inner equilateral triangles & area difference law ($+9\det_\omega$), Fermat–Torricelli $120^\circ$ rotation, length quartic, & exact concurrence ($\det_3=0$), planar Viviani area partition & all-$n$ volume-cancellation step, and Van Aubel's quadrilateral theorem + Thébault's First Theorem over $\mathbb{Z}[i]$.
5. **Simson–Wallace Pedal Line, Heron–Bretschneider–Brahmagupta, Erdős–Mordell, Stewart, and All-$d$ Leibniz (Theorems 22–26):** Simson–Wallace pedal collinearity passing through $(P+H)/2$ on the nine-point circle, Bretschneider–Brahmagupta exact cyclic bridge $4(pq-ac-bd)(pq+ac+bd)$, **Single-Square Bankoff Erdős–Mordell Deficit** plus cleared AM–GM aggregation, Stewart–Apollonius–bisector length tower, and universal all-$d$ Leibniz weighted barycentric inertia with planar $4(2\Delta)^2 R^2 = a^2 b^2 c^2$.

## Repository Structure

- `lean/ProjectiveTriangleConicGeometry.lean` — 26 standalone zero-Mathlib Lean 4.36.0 theorems.
- `lean/AuditAxioms.lean` — 1:1 `#print axioms` audit across all 26 theorems.
- `scripts/verify_zero_float.py` — AST-enforced zero-float/zero-division SymPy verifier.
- `tests/test_projective_triangle_geometry.py` — AST-enforced `pytest` verification suite.
- `scripts/compute_fig1_coords.py` — Strictly isolated 35-digit `mpmath` Figure 1 coordinate generator.
- `paper/main.tex`, `paper/references.bib`, `paper/main.pdf` — Publication-grade A4 manuscript.

## Reproduction

```bash
cd lean && lake build && lake env lean AuditAxioms.lean
cd .. && python scripts/verify_zero_float.py && pytest -v tests/test_projective_triangle_geometry.py
```
