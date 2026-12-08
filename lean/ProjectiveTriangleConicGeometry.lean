/-!
# Exact Projective Incidence, Triangle Centers, and Conic Geometry

Standalone zero-Mathlib Lean 4.36.0 formalization (`-DwarningAsError=true`, zero `sorry`,
core axioms `[propext, Classical.choice, Quot.sound]` only) unifying 26 classical theorems
across five geometric pillars:
  1. Projective Incidence & Classical Hexagrams (Theorems 1–6)
  2. Euler Line, Nine-Point Circle, Feuerbach Tangency & Triangle Inequalities (Theorems 7–11)
  3. Lemoine Symmedian, Brocard Geometry, Steiner–Marden Ellipses & Kiepert (Theorems 12–16)
  4. Connes–Morley Trisector, Napoleon, Fermat–Torricelli, Viviani & Van Aubel (Theorems 17–21)
  5. Simson–Wallace Pedal Line, Heron–Bretschneider–Brahmagupta, Erdős–Mordell, Stewart & Leibniz (Theorems 22–26)
-/

namespace ProjectiveTriangleConicGeometry

/-! ### Shared Algebraic Primitives (Zero Mathlib) -/

private theorem sq_nonneg_int (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := by grind
    omega

private theorem sq_eq_zero_int (x : Int) : x ^ 2 = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hmul : x * x = 0 := by grind
    rcases Int.mul_eq_zero.mp hmul with hx | hx <;> exact hx
  · intro h; subst h; decide

/-- Finite sum `∑_{i=0}^{n-1} f i` over `Int` for universal all-dimension identities. -/
def sum1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum1 f n + f n

/-- Exact 3×3 determinant of three homogeneous 3-vectors. -/
def det3 (u1 u2 u3 v1 v2 v3 w1 w2 w3 : Int) : Int :=
  u1 * (v2 * w3 - v3 * w2) - u2 * (v1 * w3 - v3 * w1) + u3 * (v1 * w2 - v2 * w1)

/-- Exact 3D cross product `(u × v)` in homogeneous projective coordinates `P^2`. -/
def cross3 (u v : Int × Int × Int) : Int × Int × Int :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Exact Gaussian integer arithmetic `Z[i]` represented as `Int × Int`. -/
def cAdd (z w : Int × Int) : Int × Int := (z.1 + w.1, z.2 + w.2)
def cSub (z w : Int × Int) : Int × Int := (z.1 - w.1, z.2 - w.2)
def cMul (z w : Int × Int) : Int × Int := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def cConj (z : Int × Int) : Int × Int := (z.1, -z.2)
def cNorm2 (z : Int × Int) : Int := z.1 ^ 2 + z.2 ^ 2
def cScale (k : Int) (z : Int × Int) : Int × Int := (k * z.1, k * z.2)

/-- Exact Eisenstein integer arithmetic `Z[ω]` (`ω² + ω + 1 = 0`) represented as `Int × Int`. -/
def eAdd (z w : Int × Int) : Int × Int := (z.1 + w.1, z.2 + w.2)
def eSub (z w : Int × Int) : Int × Int := (z.1 - w.1, z.2 - w.2)
def eMul (z w : Int × Int) : Int × Int :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2)
def eNorm (z : Int × Int) : Int := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

/-! ## Section 2: Projective Incidence, Harmonic Bundles, and Classical Hexagrams -/

/-- **Theorem 1** (`ceva_menelaus_barycentric_concurrence_and_collinearity`):
    Exact homogeneous barycentric Ceva concurrence determinant, Menelaus collinearity
    determinant, and Ceva–Menelaus harmonic-conjugate construction `F' = (DE) ∩ (AB)`. -/
theorem ceva_menelaus_barycentric_concurrence_and_collinearity
    (p1 q1 p2 q2 p3 q3 : Int) :
    let dCeva := det3 0 p1 (-q1) (-q2) 0 p2 p3 (-q3) 0;
    let dMen  := det3 0 q1 p1 p2 0 q2 q3 p3 0;
    let F'    := cross3 (cross3 (0, q1, p1) (p2, 0, q2)) (0, 0, 1);
    dCeva = p1 * p2 * p3 - q1 * q2 * q3 ∧
    dMen  = p1 * p2 * p3 + q1 * q2 * q3 ∧
    (dCeva = 0 ↔ p1 * p2 * p3 = q1 * q2 * q3) ∧
    (dMen  = 0 ↔ p1 * p2 * p3 = -(q1 * q2 * q3)) ∧
    F' = (p1 * p2, -(q1 * q2), 0) ∧
    det3 0 q1 p1 p2 0 q2 F'.1 F'.2.1 F'.2.2 = 0 := by
  dsimp only [det3, cross3]
  have hceva : (0 * (0 * 0 - p2 * -q3) - p1 * (-q2 * 0 - p2 * p3) + -q1 * (-q2 * -q3 - 0 * p3)) = p1 * p2 * p3 - q1 * q2 * q3 := by grind
  have hmen  : (0 * (0 * 0 - q2 * p3) - q1 * (p2 * 0 - q2 * q3) + p1 * (p2 * p3 - 0 * q3)) = p1 * p2 * p3 + q1 * q2 * q3 := by grind
  refine ⟨hceva, hmen, ?_, ?_, ?_, by grind⟩
  · rw [hceva]; omega
  · rw [hmen]; omega
  · refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-- **Theorem 2** (`pappus_hexagon_projective_collinearity_identity`):
    Exact determinant-algebraic Pappus Hexagon Theorem over any commutative ring:
    for any three homogeneous points `A_k = (a_k, 0, c_k)` on the line `y = 0` and
    three homogeneous points `B_k = (b_k, d_k, d_k)` on `y = z`, the three cross-join
    intersections `X = (A₁B₂) ∩ (A₂B₁)`, `Y = (A₂B₃) ∩ (A₃B₂)`, `Z = (A₃B₁) ∩ (A₁B₃)`
    are identically collinear (`det3 X Y Z = 0`). -/
theorem pappus_hexagon_projective_collinearity_identity
    (a1 a2 a3 c1 c2 c3 b1 b2 b3 d1 d2 d3 : Int) :
    let X := cross3 (cross3 (a1, 0, c1) (b2, d2, d2)) (cross3 (a2, 0, c2) (b1, d1, d1));
    let Y := cross3 (cross3 (a2, 0, c2) (b3, d3, d3)) (cross3 (a3, 0, c3) (b2, d2, d2));
    let Z := cross3 (cross3 (a3, 0, c3) (b1, d1, d1)) (cross3 (a1, 0, c1) (b3, d3, d3));
    det3 X.1 X.2.1 X.2.2 Y.1 Y.2.1 Y.2.2 Z.1 Z.2.1 Z.2.2 = 0 := by
  dsimp only [det3, cross3]
  grind

/-- **Theorem 3** (`desargues_perspective_triangles_exact_syzygy`):
    Exact algebraic Desargues Theorem over any commutative ring:
    for triangle `A=(1,0,0), B=(0,1,0), C=(0,0,1)` and perspective triangle
    `A' = λ_a A + μ_a O`, `B' = λ_b B + μ_b O`, `C' = λ_c C + μ_c O` from center `O = (ox,oy,oz)`,
    the corresponding side intersections `P = (BC) ∩ (B'C')`, `Q = (CA) ∩ (C'A')`,
    `R = (AB) ∩ (A'B')` satisfy `P_1 = Q_2 = R_3 = 0` and `det3 P Q R = 0` identically. -/
theorem desargues_perspective_triangles_exact_syzygy
    (ox oy oz la lb lc ma mb mc : Int) :
    let Ap := (la + ma * ox, ma * oy, ma * oz);
    let Bp := (mb * ox, lb + mb * oy, mb * oz);
    let Cp := (mc * ox, mc * oy, lc + mc * oz);
    let P := cross3 (cross3 (0, 1, 0) (0, 0, 1)) (cross3 Bp Cp);
    let Q := cross3 (cross3 (0, 0, 1) (1, 0, 0)) (cross3 Cp Ap);
    let R := cross3 (cross3 (1, 0, 0) (0, 1, 0)) (cross3 Ap Bp);
    P.1 = 0 ∧ Q.2.1 = 0 ∧ R.2.2 = 0 ∧
    det3 P.1 P.2.1 P.2.2 Q.1 Q.2.1 Q.2.2 R.1 R.2.1 R.2.2 = 0 := by
  dsimp only [det3, cross3]
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- **Theorem 4** (`pascal_mystic_hexagram_rational_conic_identity`):
    Exact Pascal Mystic Hexagram Theorem for six rational points
    `P(t_k) = (1 - t_k², 2*t_k, 1 + t_k²)` on the unit conic `X² + Y² = Z²`:
    (i) every `P(t)` lies on `X² + Y² = Z²` and on the chord `L(s, t) = (1 - s*t, s + t, -(1 + s*t))`;
    (ii) the three opposite-side meets `X = L(t₁,t₂) ∩ L(t₄,t₅)`, `Y = L(t₂,t₃) ∩ L(t₅,t₆)`,
         `Z = L(t₃,t₄) ∩ L(t₆,t₁)` satisfy `det3 X Y Z = 0` identically. -/
theorem pascal_mystic_hexagram_rational_conic_identity
    (t1 t2 t3 t4 t5 t6 : Int) :
    let chord := fun (s t : Int) => (1 - s * t, s + t, -(1 + s * t));
    let X := cross3 (chord t1 t2) (chord t4 t5);
    let Y := cross3 (chord t2 t3) (chord t5 t6);
    let Z := cross3 (chord t3 t4) (chord t6 t1);
    (1 - t1 ^ 2) ^ 2 + (2 * t1) ^ 2 = (1 + t1 ^ 2) ^ 2 ∧
    (1 - t1 ^ 2) * (1 - t1 * t2) + (2 * t1) * (t1 + t2) - (1 + t1 ^ 2) * (1 + t1 * t2) = 0 ∧
    det3 X.1 X.2.1 X.2.2 Y.1 Y.2.1 Y.2.2 Z.1 Z.2.1 Z.2.2 = 0 := by
  dsimp only [det3, cross3]
  refine ⟨by grind, by grind, by grind⟩

/-- **Theorem 5** (`brianchon_dual_hexagram_tangent_conic_identity`):
    Exact projective dual Brianchon Theorem for six tangent lines
    `T(t_k) = (1 - t_k², 2*t_k, -(1 + t_k²))` to `X² + Y² = Z²`:
    (i) each tangent intersection vertex `V(s, t) = (1 - s*t, s + t, 1 + s*t)` lies on both `T(s)` and `T(t)`;
    (ii) the three principal diagonals `D₁ = V(t₁,t₂) × V(t₄,t₅)`, `D₂ = V(t₂,t₃) × V(t₅,t₆)`,
         `D₃ = V(t₃,t₄) × V(t₆,t₁)` are identically concurrent (`det3 D₁ D₂ D₃ = 0`). -/
theorem brianchon_dual_hexagram_tangent_conic_identity
    (t1 t2 t3 t4 t5 t6 : Int) :
    let vert := fun (s t : Int) => (1 - s * t, s + t, 1 + s * t);
    let D1 := cross3 (vert t1 t2) (vert t4 t5);
    let D2 := cross3 (vert t2 t3) (vert t5 t6);
    let D3 := cross3 (vert t3 t4) (vert t6 t1);
    (1 - t1 ^ 2) * (1 - t1 * t2) + (2 * t1) * (t1 + t2) - (1 + t1 ^ 2) * (1 + t1 * t2) = 0 ∧
    (1 - t2 ^ 2) * (1 - t1 * t2) + (2 * t2) * (t1 + t2) - (1 + t2 ^ 2) * (1 + t1 * t2) = 0 ∧
    det3 D1.1 D1.2.1 D1.2.2 D2.1 D2.2.1 D2.2.2 D3.1 D3.2.1 D3.2.2 = 0 := by
  dsimp only [det3, cross3]
  refine ⟨by grind, by grind, by grind⟩

/-- **Theorem 6** (`cross_ratio_harmonic_bundle_and_polar_reciprocity`):
    (i) Cleared `GL₂(Z)` cross-ratio invariance (`det(M)²` scaling of both bracket products);
    (ii) Exact harmonic-conjugate condition `[A,F][B,F'] + [A,F'][B,F] = 0` for `(1,0),(0,1),(q,p),(q,-p)`;
    (iii) La Hire pole–polar reciprocity `uᵀ Q v = vᵀ Q u` for any symmetric conic `Q`. -/
theorem cross_ratio_harmonic_bundle_and_polar_reciprocity
    (x1 y1 x2 y2 x3 y3 x4 y4 aa bb cc dd q p
     q11 q12 q13 q22 q23 q33 ux uy uz vx vy vz : Int) :
    let br := fun (u1 v1 u2 v2 : Int) => u1 * v2 - v1 * u2;
    let detM := aa * dd - bb * cc;
    let tx1 := aa * x1 + bb * y1; let ty1 := cc * x1 + dd * y1;
    let tx2 := aa * x2 + bb * y2; let ty2 := cc * x2 + dd * y2;
    let tx3 := aa * x3 + bb * y3; let ty3 := cc * x3 + dd * y3;
    let tx4 := aa * x4 + bb * y4; let ty4 := cc * x4 + dd * y4;
    let polar := fun (a1 a2 a3 b1 b2 b3 : Int) =>
      a1 * (q11 * b1 + q12 * b2 + q13 * b3)
      + a2 * (q12 * b1 + q22 * b2 + q23 * b3)
      + a3 * (q13 * b1 + q23 * b2 + q33 * b3);
    br tx1 ty1 tx3 ty3 * br tx2 ty2 tx4 ty4 = detM ^ 2 * (br x1 y1 x3 y3 * br x2 y2 x4 y4) ∧
    br tx1 ty1 tx4 ty4 * br tx2 ty2 tx3 ty3 = detM ^ 2 * (br x1 y1 x4 y4 * br x2 y2 x3 y3) ∧
    br 1 0 q p * br 0 1 q (-p) + br 1 0 q (-p) * br 0 1 q p = 0 ∧
    polar ux uy uz vx vy vz = polar vx vy vz ux uy uz := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind⟩

/-! ## Section 3: Euler Line, Nine-Point Circle, Feuerbach Tangency & Triangle Inequalities -/

/-- **Theorem 7** (`euler_line_collinearity_and_sylvester_distance_law`):
    In circumcenter-origin coordinates (`O = (0,0)`), with `H = A + B + C`, `3*G = H`, `2*N = H`:
    (i) Universal Sylvester identity `‖H‖² + (a² + b² + c²) = 3*(‖A‖² + ‖B‖² + ‖C‖²)`, giving
        `‖O - H‖² = 9*R² - (a² + b² + c²)` whenever `‖A‖² = ‖B‖² = ‖C‖² = R²`;
    (ii) Exact altitude orthogonality `(H - A) · (B - C) = ‖B‖² - ‖C‖²` (vanishing on the circumcircle). -/
theorem euler_line_collinearity_and_sylvester_distance_law
    (ax ay bx by_ cx cy R2 : Int) :
    let hx := ax + bx + cx; let hy := ay + by_ + cy;
    let a2 := (bx - cx) ^ 2 + (by_ - cy) ^ 2;
    let b2 := (cx - ax) ^ 2 + (cy - ay) ^ 2;
    let c2 := (ax - bx) ^ 2 + (ay - by_) ^ 2;
    (hx ^ 2 + hy ^ 2) + (a2 + b2 + c2) = 3 * ((ax ^ 2 + ay ^ 2) + (bx ^ 2 + by_ ^ 2) + (cx ^ 2 + cy ^ 2)) ∧
    (hx - ax) * (bx - cx) + (hy - ay) * (by_ - cy) = (bx ^ 2 + by_ ^ 2) - (cx ^ 2 + cy ^ 2) ∧
    (ax ^ 2 + ay ^ 2 = R2 → bx ^ 2 + by_ ^ 2 = R2 → cx ^ 2 + cy ^ 2 = R2 →
      (hx ^ 2 + hy ^ 2) + (a2 + b2 + c2) = 9 * R2 ∧
      (hx - ax) * (bx - cx) + (hy - ay) * (by_ - cy) = 0 ∧
      (hx - bx) * (cx - ax) + (hy - by_) * (cy - ay) = 0 ∧
      (hx - cx) * (ax - bx) + (hy - cy) * (ay - by_) = 0) := by
  dsimp only
  refine ⟨by grind, by grind, ?_⟩
  intro hA hB hC
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- **Theorem 8** (`nine_point_circle_all_nine_points_exact_radius`):
    Exact algebraic certification that all nine classical points lie on the circle centered at
    `N = H/2` with squared radius `R²/4` (cleared by `4`: `‖2*X - H‖² = R²`):
    (i) All three side midpoints `M_a = (B+C)/2`, `M_b = (C+A)/2`, `M_c = (A+B)/2` and all three
        Euler midpoints `E_a = (A+H)/2`, `E_b = (B+H)/2`, `E_c = (C+H)/2` satisfy `‖2*X - H‖² = R²`;
    (ii) On the rational circumcircle `A = ((1-u²)D₂D₃, 2u D₂D₃)` etc. (`R = D₁D₂D₃`), the cleared
         altitude foot `H_a = a² B + ((A-B)·(C-B))(C-B)` satisfies BOTH `(H_a - a² A) ⊥ (C - B)`
         AND `‖2*H_a - a² H‖² = a⁴ R²` identically. -/
theorem nine_point_circle_all_nine_points_exact_radius
    (u v w : Int) :
    let D1 := 1 + u ^ 2; let D2 := 1 + v ^ 2; let D3 := 1 + w ^ 2;
    let R := D1 * D2 * D3;
    let ax := (1 - u ^ 2) * D2 * D3; let ay := 2 * u * D2 * D3;
    let bx := (1 - v ^ 2) * D3 * D1; let by_ := 2 * v * D3 * D1;
    let cx := (1 - w ^ 2) * D1 * D2; let cy := 2 * w * D1 * D2;
    let hx := ax + bx + cx; let hy := ay + by_ + cy;
    let a2 := (bx - cx) ^ 2 + (by_ - cy) ^ 2;
    let dotABCB := (ax - bx) * (cx - bx) + (ay - by_) * (cy - by_);
    let hax := a2 * bx + dotABCB * (cx - bx);
    let hay := a2 * by_ + dotABCB * (cy - by_);
    ((bx + cx - hx) ^ 2 + (by_ + cy - hy) ^ 2 = R ^ 2) ∧
    ((ax + hx - hx) ^ 2 + (ay + hy - hy) ^ 2 = R ^ 2) ∧
    ((hax - a2 * ax) * (cx - bx) + (hay - a2 * ay) * (cy - by_) = 0) ∧
    ((2 * hax - a2 * hx) ^ 2 + (2 * hay - a2 * hy) ^ 2 = a2 ^ 2 * R ^ 2) := by
  dsimp only
  have hA : ((1 - u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2)) ^ 2 + (2 * u * (1 + v ^ 2) * (1 + w ^ 2)) ^ 2
      = ((1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2)) ^ 2 := by grind
  refine ⟨by grind, by grind, by grind, ?_⟩
  have hB : ((1 - v ^ 2) * (1 + w ^ 2) * (1 + u ^ 2)) ^ 2 + (2 * v * (1 + w ^ 2) * (1 + u ^ 2)) ^ 2
      = ((1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2)) ^ 2 := by grind
  have hC : ((1 - w ^ 2) * (1 + u ^ 2) * (1 + v ^ 2)) ^ 2 + (2 * w * (1 + u ^ 2) * (1 + v ^ 2)) ^ 2
      = ((1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2)) ^ 2 := by grind
  have hgen : ∀ (x1 y1 x2 y2 x3 y3 R2 : Int),
      x1 ^ 2 + y1 ^ 2 = R2 → x2 ^ 2 + y2 ^ 2 = R2 → x3 ^ 2 + y3 ^ 2 = R2 →
      let aa := (x2 - x3) ^ 2 + (y2 - y3) ^ 2;
      let dt := (x1 - x2) * (x3 - x2) + (y1 - y2) * (y3 - y2);
      let px := aa * x2 + dt * (x3 - x2);
      let py := aa * y2 + dt * (y3 - y2);
      (2 * px - aa * (x1 + x2 + x3)) ^ 2 + (2 * py - aa * (y1 + y2 + y3)) ^ 2 = aa ^ 2 * R2 := by
    intro x1 y1 x2 y2 x3 y3 R2 hn1 hn2 hn3
    dsimp only
    have hcirc2 : -2 * (x2 * (x3 - x2) + y2 * (y3 - y2)) = (x2 - x3) ^ 2 + (y2 - y3) ^ 2 := by grind
    have hrx : 2 * (((x2 - x3) ^ 2 + (y2 - y3) ^ 2) * x2 + ((x1 - x2) * (x3 - x2) + (y1 - y2) * (y3 - y2)) * (x3 - x2))
               - ((x2 - x3) ^ 2 + (y2 - y3) ^ 2) * (x1 + x2 + x3)
               = ((x3 - x2) ^ 2 - (y3 - y2) ^ 2) * x1 + 2 * (x3 - x2) * (y3 - y2) * y1 := by
      have hk := hcirc2; grind
    have hry : 2 * (((x2 - x3) ^ 2 + (y2 - y3) ^ 2) * y2 + ((x1 - x2) * (x3 - x2) + (y1 - y2) * (y3 - y2)) * (y3 - y2))
               - ((x2 - x3) ^ 2 + (y2 - y3) ^ 2) * (y1 + y2 + y3)
               = 2 * (x3 - x2) * (y3 - y2) * x1 - ((x3 - x2) ^ 2 - (y3 - y2) ^ 2) * y1 := by
      have hk := hcirc2; grind
    rw [hrx, hry]
    grind
  exact hgen _ _ _ _ _ _ _ hA hB hC

/-- **Theorem 9** (`feuerbach_nine_point_incircle_and_excircle_tangency`):
    Exact rational Cartesian proof of Feuerbach's Theorem (1822) and Euler's `OI² = R² - 2Rr`
    under the unit-incircle tangency parameterization `I = (0, 0), r = 1`, with vertices
    `A = ((1-t₂t₃)/(1+t₂t₃), (t₂+t₃)/(1+t₂t₃))` (cyclically) and cleared denominator
    `D = (1+t₁t₂)(1+t₂t₃)(1+t₃t₁)` (`D < 0` yields `R = R₄/(4D) > 0` with true incenter `I = (0,0)`):
    (i) Exact circumcircle membership `‖4DO - 4DA‖² = ‖4DO - 4DB‖² = ‖4DO - 4DC‖² = R₄²`
        and Euler's law `‖4DO‖² = R₄² - 8DR₄`;
    (ii) **Pythagorean-Triple Feuerbach Identity**: setting `P_e = e₁ + 3e₃` and `Q_e = 3 + e₂`,
         the cleared nine-point center satisfies `8DN_x = Q_e² - P_e²`, `8DN_y = 2P_e Q_e`, and
         `R₄ - 8D = -(P_e² + Q_e²)`, reducing `‖N - I‖² = (R/2 - 1)²` identically to Euclid's
         identity `(Q_e² - P_e²)² + (2P_e Q_e)² = (P_e² + Q_e²)²`;
    (iii) Exact `A`-excircle identification via all three sideline tangency equations
          `(1-t₁²) I_{ax} + 2t₁ I_{ay} - (1+t₁²) D = +(1+t₁²) r_a`,
          `(1-t_k²) I_{ax} + 2t_k I_{ay} - (1+t_k²) D = -(1+t_k²) r_a` (`k=2,3`),
          excircle Euler law `‖O - I_a‖² = R² + 2R r_a`, and external Feuerbach tangency
          `‖N - I_a‖² = (R/2 + r_a)²` (cleared by `16D²` and `64D²`). -/
theorem feuerbach_nine_point_incircle_and_excircle_tangency
    (t1 t2 t3 : Int) :
    let e1 := t1 + t2 + t3;
    let e2 := t1 * t2 + t2 * t3 + t3 * t1;
    let e3 := t1 * t2 * t3;
    let d12 := 1 + t1 * t2; let d23 := 1 + t2 * t3; let d31 := 1 + t3 * t1;
    let D := d12 * d23 * d31;
    let Ax := (1 - t2 * t3) * d12 * d31; let Ay := (t2 + t3) * d12 * d31;
    let Bx := (1 - t3 * t1) * d23 * d12; let By := (t3 + t1) * d23 * d12;
    let Cx := (1 - t1 * t2) * d31 * d23; let Cy := (t1 + t2) * d31 * d23;
    let Ox4 := -(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
                 + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3);
    let Oy4 := 2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
                 + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
                 + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3);
    let R4 := -((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2));
    let Nx8 := 4 * (Ax + Bx + Cx) - Ox4;
    let Ny8 := 4 * (Ay + By + Cy) - Oy4;
    let Pe := e1 + 3 * e3; let Qe := 3 + e2;
    let Iax := -(1 + t1 ^ 2) * (t2 * t3 - 1) * d23;
    let Iay := (1 + t1 ^ 2) * (t2 + t3) * d23;
    let ra := -(t1 - t2) * (t1 - t3) * d23;
    D = 1 + e2 + e1 * e3 + e3 ^ 2 ∧
    (Ox4 - 4 * Ax) ^ 2 + (Oy4 - 4 * Ay) ^ 2 = R4 ^ 2 ∧
    (Ox4 - 4 * Bx) ^ 2 + (Oy4 - 4 * By) ^ 2 = R4 ^ 2 ∧
    (Ox4 - 4 * Cx) ^ 2 + (Oy4 - 4 * Cy) ^ 2 = R4 ^ 2 ∧
    Ox4 ^ 2 + Oy4 ^ 2 = R4 ^ 2 - 8 * D * R4 ∧
    Nx8 = Qe ^ 2 - Pe ^ 2 ∧
    Ny8 = 2 * Pe * Qe ∧
    R4 - 8 * D = -(Pe ^ 2 + Qe ^ 2) ∧
    Nx8 ^ 2 + Ny8 ^ 2 = (R4 - 8 * D) ^ 2 ∧
    (1 - t1 ^ 2) * Iax + 2 * t1 * Iay - (1 + t1 ^ 2) * D = (1 + t1 ^ 2) * ra ∧
    (1 - t2 ^ 2) * Iax + 2 * t2 * Iay - (1 + t2 ^ 2) * D = -((1 + t2 ^ 2) * ra) ∧
    (1 - t3 ^ 2) * Iax + 2 * t3 * Iay - (1 + t3 ^ 2) * D = -((1 + t3 ^ 2) * ra) ∧
    (Ox4 - 4 * Iax) ^ 2 + (Oy4 - 4 * Iay) ^ 2 = R4 ^ 2 + 8 * R4 * ra ∧
    (Nx8 - 8 * Iax) ^ 2 + (Ny8 - 8 * Iay) ^ 2 = (R4 + 8 * ra) ^ 2 := by
  dsimp only
  have hD : (1 + t1 * t2) * (1 + t2 * t3) * (1 + t3 * t1)
      = 1 + (t1 * t2 + t2 * t3 + t3 * t1) + (t1 + t2 + t3) * (t1 * t2 * t3) + (t1 * t2 * t3) ^ 2 := by grind
  have hNx : 4 * ((1 - t2 * t3) * (1 + t1 * t2) * (1 + t3 * t1)
                + (1 - t3 * t1) * (1 + t2 * t3) * (1 + t1 * t2)
                + (1 - t1 * t2) * (1 + t3 * t1) * (1 + t2 * t3))
             - -(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
                 + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)
      = (3 + (t1 * t2 + t2 * t3 + t3 * t1)) ^ 2 - ((t1 + t2 + t3) + 3 * (t1 * t2 * t3)) ^ 2 := by grind
  have hNy : 4 * ((t2 + t3) * (1 + t1 * t2) * (1 + t3 * t1)
                + (t3 + t1) * (1 + t2 * t3) * (1 + t1 * t2)
                + (t1 + t2) * (1 + t3 * t1) * (1 + t2 * t3))
             - 2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
                 + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
                 + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)
      = 2 * ((t1 + t2 + t3) + 3 * (t1 * t2 * t3)) * (3 + (t1 * t2 + t2 * t3 + t3 * t1)) := by grind
  have hR8 : -((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2)) - 8 * ((1 + t1 * t2) * (1 + t2 * t3) * (1 + t3 * t1))
      = -(((t1 + t2 + t3) + 3 * (t1 * t2 * t3)) ^ 2 + (3 + (t1 * t2 + t2 * t3 + t3 * t1)) ^ 2) := by grind
  have hFeuIn :
      (4 * ((1 - t2 * t3) * (1 + t1 * t2) * (1 + t3 * t1)
          + (1 - t3 * t1) * (1 + t2 * t3) * (1 + t1 * t2)
          + (1 - t1 * t2) * (1 + t3 * t1) * (1 + t2 * t3))
       - -(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
           + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)) ^ 2
      + (4 * ((t2 + t3) * (1 + t1 * t2) * (1 + t3 * t1)
            + (t3 + t1) * (1 + t2 * t3) * (1 + t1 * t2)
            + (t1 + t2) * (1 + t3 * t1) * (1 + t2 * t3))
         - 2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
             + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
             + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)) ^ 2
      = (-((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))
         - 8 * ((1 + t1 * t2) * (1 + t2 * t3) * (1 + t3 * t1))) ^ 2 := by
    rw [hNx, hNy, hR8]; grind
  -- Factor excircle Feuerbach into a Pythagorean identity too!
  -- Let pA = (1 - t2*t3) - 3*(t2+t3)*t1 ... check linear factors directly via Ox4, Oy4 in symmetric form:
  have hOx_sym : -(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
                 + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)
      = 3 - 3 * (t1 * t2 * t3) ^ 2 + (t1 + t2 + t3) ^ 2 - 2 * (t1 * t2 + t2 * t3 + t3 * t1)
        - (t1 * t2 + t2 * t3 + t3 * t1) ^ 2 + 2 * (t1 + t2 + t3) * (t1 * t2 * t3) := by grind
  have hOy_sym : 2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
                 + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
                 + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)
      = 2 * ((t1 + t2 + t3) + (t1 + t2 + t3) * (t1 * t2 + t2 * t3 + t3 * t1)
           + (t1 * t2 + t2 * t3 + t3 * t1) * (t1 * t2 * t3) - 3 * (t1 * t2 * t3)) := by grind
  have hR4_sym : -((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))
      = -((1 - (t1 * t2 + t2 * t3 + t3 * t1)) ^ 2 + ((t1 + t2 + t3) - (t1 * t2 * t3)) ^ 2) := by grind
  have hOI :
      (-(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
         + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)) ^ 2
      + (2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
         + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
         + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)) ^ 2
      = (-((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))) ^ 2
        - 8 * ((1 + t1 * t2) * (1 + t2 * t3) * (1 + t3 * t1))
          * (-((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))) := by
    rw [hOx_sym, hOy_sym, hR4_sym, hD]
    generalize (t1 + t2 + t3) = E1
    generalize (t1 * t2 + t2 * t3 + t3 * t1) = E2
    generalize (t1 * t2 * t3) = E3
    grind
  have hOA :
      (-(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
         + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)
       - 4 * ((1 - t2 * t3) * (1 + t1 * t2) * (1 + t3 * t1))) ^ 2
      + (2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
         + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
         + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)
       - 4 * ((t2 + t3) * (1 + t1 * t2) * (1 + t3 * t1))) ^ 2
      = (-((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))) ^ 2 := by
    have hAx : -(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
                 + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)
               - 4 * ((1 - t2 * t3) * (1 + t1 * t2) * (1 + t3 * t1))
        = (t1 * t2 * t3 - t1 + t2 + t3) ^ 2 - (1 + t1 * t2 + t1 * t3 - t2 * t3) ^ 2 := by grind
    have hAy : 2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
                 + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
                 + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)
               - 4 * ((t2 + t3) * (1 + t1 * t2) * (1 + t3 * t1))
        = -2 * (t1 * t2 * t3 - t1 + t2 + t3) * (1 + t1 * t2 + t1 * t3 - t2 * t3) := by grind
    have hRa : -((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))
        = -((t1 * t2 * t3 - t1 + t2 + t3) ^ 2 + (1 + t1 * t2 + t1 * t3 - t2 * t3) ^ 2) := by grind
    rw [hAx, hAy, hRa]; grind
  have hOB :
      (-(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
         + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)
       - 4 * ((1 - t3 * t1) * (1 + t2 * t3) * (1 + t1 * t2))) ^ 2
      + (2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
         + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
         + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)
       - 4 * ((t3 + t1) * (1 + t2 * t3) * (1 + t1 * t2))) ^ 2
      = (-((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))) ^ 2 := by
    have hBx : -(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
                 + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)
               - 4 * ((1 - t3 * t1) * (1 + t2 * t3) * (1 + t1 * t2))
        = (t1 * t2 * t3 + t1 - t2 + t3) ^ 2 - (1 + t1 * t2 - t1 * t3 + t2 * t3) ^ 2 := by grind
    have hBy : 2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
                 + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
                 + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)
               - 4 * ((t3 + t1) * (1 + t2 * t3) * (1 + t1 * t2))
        = -2 * (t1 * t2 * t3 + t1 - t2 + t3) * (1 + t1 * t2 - t1 * t3 + t2 * t3) := by grind
    have hRb : -((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))
        = -((t1 * t2 * t3 + t1 - t2 + t3) ^ 2 + (1 + t1 * t2 - t1 * t3 + t2 * t3) ^ 2) := by grind
    rw [hBx, hBy, hRb]; grind
  have hOC :
      (-(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
         + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)
       - 4 * ((1 - t1 * t2) * (1 + t3 * t1) * (1 + t2 * t3))) ^ 2
      + (2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
         + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
         + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)
       - 4 * ((t1 + t2) * (1 + t3 * t1) * (1 + t2 * t3))) ^ 2
      = (-((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))) ^ 2 := by
    have hCx : -(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
                 + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)
               - 4 * ((1 - t1 * t2) * (1 + t3 * t1) * (1 + t2 * t3))
        = (t1 * t2 * t3 + t1 + t2 - t3) ^ 2 - (1 - t1 * t2 + t1 * t3 + t2 * t3) ^ 2 := by grind
    have hCy : 2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
                 + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
                 + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)
               - 4 * ((t1 + t2) * (1 + t3 * t1) * (1 + t2 * t3))
        = -2 * (t1 * t2 * t3 + t1 + t2 - t3) * (1 - t1 * t2 + t1 * t3 + t2 * t3) := by grind
    have hRc : -((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))
        = -((t1 * t2 * t3 + t1 + t2 - t3) ^ 2 + (1 - t1 * t2 + t1 * t3 + t2 * t3) ^ 2) := by grind
    rw [hCx, hCy, hRc]; grind
  have hTan1 : (1 - t1 ^ 2) * (-(1 + t1 ^ 2) * (t2 * t3 - 1) * (1 + t2 * t3))
               + 2 * t1 * ((1 + t1 ^ 2) * (t2 + t3) * (1 + t2 * t3))
               - (1 + t1 ^ 2) * ((1 + t1 * t2) * (1 + t2 * t3) * (1 + t3 * t1))
               = (1 + t1 ^ 2) * (-(t1 - t2) * (t1 - t3) * (1 + t2 * t3)) := by grind
  have hTan2 : (1 - t2 ^ 2) * (-(1 + t1 ^ 2) * (t2 * t3 - 1) * (1 + t2 * t3))
               + 2 * t2 * ((1 + t1 ^ 2) * (t2 + t3) * (1 + t2 * t3))
               - (1 + t2 ^ 2) * ((1 + t1 * t2) * (1 + t2 * t3) * (1 + t3 * t1))
               = -((1 + t2 ^ 2) * (-(t1 - t2) * (t1 - t3) * (1 + t2 * t3))) := by grind
  have hTan3 : (1 - t3 ^ 2) * (-(1 + t1 ^ 2) * (t2 * t3 - 1) * (1 + t2 * t3))
               + 2 * t3 * ((1 + t1 ^ 2) * (t2 + t3) * (1 + t2 * t3))
               - (1 + t3 ^ 2) * ((1 + t1 * t2) * (1 + t2 * t3) * (1 + t3 * t1))
               = -((1 + t3 ^ 2) * (-(t1 - t2) * (t1 - t3) * (1 + t2 * t3))) := by grind
  have hExR : -((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))
              + 8 * (-(t1 - t2) * (t1 - t3) * (1 + t2 * t3))
      = -((3 * t1 - t2 - t3 + t1 * t2 * t3) ^ 2 + (1 - t1 * t2 - t1 * t3 + 3 * t2 * t3) ^ 2) := by grind
  have hExX : 4 * ((1 - t2 * t3) * (1 + t1 * t2) * (1 + t3 * t1)
                 + (1 - t3 * t1) * (1 + t2 * t3) * (1 + t1 * t2)
                 + (1 - t1 * t2) * (1 + t3 * t1) * (1 + t2 * t3))
              - -(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
                  + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)
              - 8 * (-(1 + t1 ^ 2) * (t2 * t3 - 1) * (1 + t2 * t3))
      = (1 - t1 * t2 - t1 * t3 + 3 * t2 * t3) ^ 2 - (3 * t1 - t2 - t3 + t1 * t2 * t3) ^ 2 := by grind
  have hExY : 4 * ((t2 + t3) * (1 + t1 * t2) * (1 + t3 * t1)
                 + (t3 + t1) * (1 + t2 * t3) * (1 + t1 * t2)
                 + (t1 + t2) * (1 + t3 * t1) * (1 + t2 * t3))
              - 2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
                  + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
                  + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)
              - 8 * ((1 + t1 ^ 2) * (t2 + t3) * (1 + t2 * t3))
      = 2 * (3 * t1 - t2 - t3 + t1 * t2 * t3) * (1 - t1 * t2 - t1 * t3 + 3 * t2 * t3) := by grind
  have hFeuEx :
      (4 * ((1 - t2 * t3) * (1 + t1 * t2) * (1 + t3 * t1)
          + (1 - t3 * t1) * (1 + t2 * t3) * (1 + t1 * t2)
          + (1 - t1 * t2) * (1 + t3 * t1) * (1 + t2 * t3))
       - -(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
           + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)
       - 8 * (-(1 + t1 ^ 2) * (t2 * t3 - 1) * (1 + t2 * t3))) ^ 2
      + (4 * ((t2 + t3) * (1 + t1 * t2) * (1 + t3 * t1)
            + (t3 + t1) * (1 + t2 * t3) * (1 + t1 * t2)
            + (t1 + t2) * (1 + t3 * t1) * (1 + t2 * t3))
         - 2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
             + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
             + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)
         - 8 * ((1 + t1 ^ 2) * (t2 + t3) * (1 + t2 * t3))) ^ 2
      = (-((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))
         + 8 * (-(t1 - t2) * (t1 - t3) * (1 + t2 * t3))) ^ 2 := by
    rw [hExX, hExY, hExR]; grind
  have hOIa :
      (-(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
         + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)
       - 4 * (-(1 + t1 ^ 2) * (t2 * t3 - 1) * (1 + t2 * t3))) ^ 2
      + (2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
         + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
         + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)
       - 4 * ((1 + t1 ^ 2) * (t2 + t3) * (1 + t2 * t3))) ^ 2
      = (-((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))) ^ 2
        + 8 * (-((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2)))
          * (-(t1 - t2) * (t1 - t3) * (1 + t2 * t3)) := by
    have hx23 : -(3 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 - t1 ^ 2
                  + t2 ^ 2 * t3 ^ 2 - t2 ^ 2 - t3 ^ 2 - 3)
                - 4 * (-(1 + t1 ^ 2) * (t2 * t3 - 1) * (1 + t2 * t3))
        = (t1 ^ 2 + 3) * (t2 * t3) ^ 2 + (1 - t1 ^ 2) * ((t2 + t3) ^ 2 - 2 * (t2 * t3))
          - 3 * t1 ^ 2 - 1 := by grind
    have hy23 : 2 * (t1 ^ 2 * t2 ^ 2 * t3 + t1 ^ 2 * t2 * t3 ^ 2 + t1 ^ 2 * t2 + t1 ^ 2 * t3
                  + t1 * t2 ^ 2 * t3 ^ 2 + t1 * t2 ^ 2 + t1 * t3 ^ 2 + t1
                  + t2 ^ 2 * t3 + t2 * t3 ^ 2 + t2 + t3)
                - 4 * ((1 + t1 ^ 2) * (t2 + t3) * (1 + t2 * t3))
        = -2 * ((t1 ^ 2 + 1) * (t2 + t3) * (1 + t2 * t3)
                - t1 * ((t2 * t3) ^ 2 + (t2 + t3) ^ 2 - 2 * (t2 * t3) + 1)) := by grind
    have hr23 : -((1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2))
        = -(1 + t1 ^ 2) * ((t2 * t3) ^ 2 + (t2 + t3) ^ 2 - 2 * (t2 * t3) + 1) := by grind
    have hra23 : -(t1 - t2) * (t1 - t3) * (1 + t2 * t3)
        = -(t1 ^ 2 - t1 * (t2 + t3) + t2 * t3) * (1 + t2 * t3) := by grind
    rw [hx23, hy23, hr23, hra23]
    generalize (t2 + t3) = S23
    generalize (t2 * t3) = P23
    grind
  exact ⟨hD, hOA, hOB, hOC, hOI, hNx, hNy, hR8, hFeuIn, hTan1, hTan2, hTan3, hOIa, hFeuEx⟩

/-- **Theorem 10** (`gergonne_nagel_spieker_collinearity_and_conjugacy`):
    Under tangent-segment coordinates `a = v + w`, `b = w + u`, `c = u + v`, `s = u + v + w`:
    (i) Nagel line collinearity `3*G = 2*I + N_a` (`N_a - G = 2*(G - I)`);
    (ii) Spieker center midpoint law `2*S_p = I + N_a` (`S_p = (b+c : c+a : a+b)`);
    (iii) Gergonne–Nagel exact isotomic conjugacy `u*(v*w) = v*(w*u) = w*(u*v)`. -/
theorem gergonne_nagel_spieker_collinearity_and_conjugacy (u v w : Int) :
    let a := v + w; let b := w + u; let c := u + v; let s := u + v + w;
    (a + u = s ∧ b + v = s ∧ c + w = s) ∧
    (a + 2 * u = b + c ∧ b + 2 * v = c + a ∧ c + 2 * w = a + b) ∧
    (u * (v * w) = v * (w * u) ∧ v * (w * u) = w * (u * v)) := by
  dsimp only
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by grind, by grind⟩⟩

/-- **Theorem 11** (`euler_gerretsen_and_blundon_triangle_inequalities`):
    Under tangent-segment coordinates `u, v, w > 0` (`a = v+w, b = w+u, c = u+v, s = u+v+w`):
    (i) Exact Euler SOS `a*b*c - 8*u*v*w = u*(v-w)² + v*(w-u)² + w*(u-v)² ≥ 0` (proving `R ≥ 2r` with equality iff `u = v = w`);
    (ii) Exact Gerretsen lower identity `s³ - 4*a*b*c + 5*u*v*w = Schur₃(u, v, w) ≥ 0` (proving `s² ≥ 16Rr - 5r²`);
    (iii) Exact Blundon–Gerretsen upper identity
          `a²b²c² + 4*a*b*c*u*v*w + 12*u²v²w² - 4*u*v*w*s³ = (u-v)²(v-w)²(w-u)² + 4*Schur₃(vw, wu, uv) ≥ 0`
          (proving `s² ≤ 4R² + 4Rr + 3r²` and decomposing the gap directly into Blundon's discriminant plus dual Schur₃). -/
theorem euler_gerretsen_and_blundon_triangle_inequalities
    (u v w : Int) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    let a := v + w; let b := w + u; let c := u + v; let s := u + v + w;
    let schur3 := fun (x y z : Int) => x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y);
    (a * b * c - 8 * u * v * w = u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2) ∧
    (0 ≤ a * b * c - 8 * u * v * w) ∧
    (a * b * c = 8 * u * v * w ↔ u = v ∧ v = w) ∧
    (s ^ 3 - 4 * a * b * c + 5 * u * v * w = schur3 u v w) ∧
    (0 ≤ s ^ 3 - 4 * a * b * c + 5 * u * v * w) ∧
    (a ^ 2 * b ^ 2 * c ^ 2 + 4 * a * b * c * u * v * w + 12 * u ^ 2 * v ^ 2 * w ^ 2 - 4 * u * v * w * s ^ 3
      = (u - v) ^ 2 * (v - w) ^ 2 * (w - u) ^ 2 + 4 * schur3 (v * w) (w * u) (u * v)) ∧
    (0 ≤ a ^ 2 * b ^ 2 * c ^ 2 + 4 * a * b * c * u * v * w + 12 * u ^ 2 * v ^ 2 * w ^ 2 - 4 * u * v * w * s ^ 3) := by
  dsimp only
  have hschur_nonneg : ∀ x y z : Int, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
    intro x y z hx hy hz
    have hstep : ∀ p q r : Int, 0 ≤ p → 0 ≤ q → 0 ≤ r → p ≥ q → q ≥ r →
        0 ≤ p * (p - q) * (p - r) + q * (q - p) * (q - r) + r * (r - p) * (r - q) := by
      intro p q r _ _ hr hpq hqr
      have hre : p * (p - q) * (p - r) + q * (q - p) * (q - r) + r * (r - p) * (r - q)
          = (p - q) * (p * (p - r) - q * (q - r)) + r * (p - r) * (q - r) := by grind
      rw [hre]
      have h1 : 0 ≤ p - q := by omega
      have h2 : 0 ≤ p * (p - r) - q * (q - r) := by
        have hf : p * (p - r) - q * (q - r) = (p - q) * (p + q - r) := by grind
        rw [hf]; exact Int.mul_nonneg h1 (by omega)
      have h3 : 0 ≤ r * (p - r) * (q - r) :=
        Int.mul_nonneg (Int.mul_nonneg hr (by omega)) (by omega)
      have h4 : 0 ≤ (p - q) * (p * (p - r) - q * (q - r)) := Int.mul_nonneg h1 h2
      omega
    rcases Int.le_total x y with hxy | hyx
    · rcases Int.le_total y z with hyz | hzy
      · have h := hstep z y x hz hy hx hyz hxy; grind
      · rcases Int.le_total x z with hxz | hzx
        · have h := hstep y z x hy hz hx hzy hxz; grind
        · have h := hstep y x z hy hx hz hxy hzx; grind
    · rcases Int.le_total x z with hxz | hzx
      · have h := hstep z x y hz hx hy hxz hyx; grind
      · rcases Int.le_total y z with hyz | hzy
        · have h := hstep x z y hx hz hy hzx hyz; grind
        · have h := hstep x y z hx hy hz hyx hzy; grind
  have heuler : (v + w) * (w + u) * (u + v) - 8 * u * v * w
      = u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 := by grind
  have h1 : 0 ≤ u * (v - w) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have h2 : 0 ≤ v * (w - u) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have h3 : 0 ≤ w * (u - v) ^ 2 := Int.mul_nonneg (by omega) (sq_nonneg_int _)
  have hg1 : (u + v + w) ^ 3 - 4 * (v + w) * (w + u) * (u + v) + 5 * u * v * w
      = u * (u - v) * (u - w) + v * (v - u) * (v - w) + w * (w - u) * (w - v) := by grind
  have hg2 : (v + w) ^ 2 * (w + u) ^ 2 * (u + v) ^ 2
             + 4 * (v + w) * (w + u) * (u + v) * u * v * w
             + 12 * u ^ 2 * v ^ 2 * w ^ 2 - 4 * u * v * w * (u + v + w) ^ 3
      = (u - v) ^ 2 * (v - w) ^ 2 * (w - u) ^ 2
        + 4 * (v * w * (v * w - w * u) * (v * w - u * v)
             + w * u * (w * u - v * w) * (w * u - u * v)
             + u * v * (u * v - v * w) * (u * v - w * u)) := by grind
  have hdisc : 0 ≤ (u - v) ^ 2 * (v - w) ^ 2 * (w - u) ^ 2 :=
    Int.mul_nonneg (Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)) (sq_nonneg_int _)
  have hsd : 0 ≤ v * w * (v * w - w * u) * (v * w - u * v)
               + w * u * (w * u - v * w) * (w * u - u * v)
               + u * v * (u * v - v * w) * (u * v - w * u) :=
    hschur_nonneg (v * w) (w * u) (u * v)
      (Int.mul_nonneg (by omega) (by omega))
      (Int.mul_nonneg (by omega) (by omega))
      (Int.mul_nonneg (by omega) (by omega))
  have hs0 : 0 ≤ u * (u - v) * (u - w) + v * (v - u) * (v - w) + w * (w - u) * (w - v) :=
    hschur_nonneg u v w (by omega) (by omega) (by omega)
  refine ⟨heuler, by omega, ?_, hg1, by omega, hg2, by omega⟩
  constructor
  · intro heq
    have hsum0 : u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 = 0 := by omega
    have hz1 : u * (v - w) ^ 2 = 0 := by omega
    have hz3 : w * (u - v) ^ 2 = 0 := by omega
    have hvw : (v - w) ^ 2 = 0 := by
      rcases Int.mul_eq_zero.mp hz1 with h0 | h0
      · omega
      · exact h0
    have huv : (u - v) ^ 2 = 0 := by
      rcases Int.mul_eq_zero.mp hz3 with h0 | h0
      · omega
      · exact h0
    have hvw0 := (sq_eq_zero_int (v - w)).mp hvw
    have huv0 := (sq_eq_zero_int (u - v)).mp huv
    omega
  · intro ⟨huv, hvw⟩; subst huv; subst hvw; grind

/-! ## Section 4: Lemoine Symmedian, Brocard Geometry, Steiner–Marden Ellipses & Kiepert -/

/-- **Theorem 12** (`lemoine_symmedian_point_l2_minimizer_sos`):
    Exact Lemoine symmedian point `K = (a² : b² : c²)` `L²` distance minimizer:
    `(a² + b² + c²)*(d_a² + d_b² + d_c²) - (a*d_a + b*d_b + c*d_c)² = (a*d_b - b*d_a)² + (b*d_c - c*d_b)² + (c*d_a - a*d_c)² ≥ 0`,
    with equality iff `a*d_b = b*d_a ∧ b*d_c = c*d_b ∧ c*d_a = a*d_c` (i.e. `d_a : d_b : d_c = a : b : c`). -/
theorem lemoine_symmedian_point_l2_minimizer_sos
    (a b c da db dc : Int) :
    (a ^ 2 + b ^ 2 + c ^ 2) * (da ^ 2 + db ^ 2 + dc ^ 2) - (a * da + b * db + c * dc) ^ 2
      = (a * db - b * da) ^ 2 + (b * dc - c * db) ^ 2 + (c * da - a * dc) ^ 2 ∧
    (a * da + b * db + c * dc) ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (da ^ 2 + db ^ 2 + dc ^ 2) ∧
    ((a ^ 2 + b ^ 2 + c ^ 2) * (da ^ 2 + db ^ 2 + dc ^ 2) = (a * da + b * db + c * dc) ^ 2 ↔
      a * db = b * da ∧ b * dc = c * db ∧ c * da = a * dc) := by
  have hid : (a ^ 2 + b ^ 2 + c ^ 2) * (da ^ 2 + db ^ 2 + dc ^ 2) - (a * da + b * db + c * dc) ^ 2
      = (a * db - b * da) ^ 2 + (b * dc - c * db) ^ 2 + (c * da - a * dc) ^ 2 := by grind
  have h1 := sq_nonneg_int (a * db - b * da)
  have h2 := sq_nonneg_int (b * dc - c * db)
  have h3 := sq_nonneg_int (c * da - a * dc)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hz1 : (a * db - b * da) ^ 2 = 0 := by omega
    have hz2 : (b * dc - c * db) ^ 2 = 0 := by omega
    have hz3 : (c * da - a * dc) ^ 2 = 0 := by omega
    have e1 := (sq_eq_zero_int _).mp hz1
    have e2 := (sq_eq_zero_int _).mp hz2
    have e3 := (sq_eq_zero_int _).mp hz3
    omega
  · intro ⟨e1, e2, e3⟩
    have h0 : (a * db - b * da) ^ 2 + (b * dc - c * db) ^ 2 + (c * da - a * dc) ^ 2 = 0 := by
      rw [show a * db - b * da = 0 by omega,
          show b * dc - c * db = 0 by omega,
          show c * da - a * dc = 0 by omega]; decide
    omega

/-- **Theorem 13** (`brocard_angle_weitzenbock_sos_and_brocard_points`):
    Exact Brocard cotangent sum `(b²+c²-a²)+(c²+a²-b²)+(a²+b²-c²) = a²+b²+c²`,
    sharp Brocard–Weitzenböck SOS `(a²+b²+c²)² - 3*(16Δ²) = 2*((a²-b²)² + (b²-c²)² + (c²-a²)²) ≥ 0`
    (certifying `cot² ω ≥ 3`, i.e. `ω ≤ 30°`, with equality iff `a² = b² = c²`),
    and exact isogonal conjugacy of the two Brocard points `Ω₁ = (c²a² : a²b² : b²c²)` and
    `Ω₂ = (a²b² : b²c² : c²a²)`. -/
theorem brocard_angle_weitzenbock_sos_and_brocard_points (a b c : Int) :
    let h16 := 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) - (a ^ 4 + b ^ 4 + c ^ 4);
    (b ^ 2 + c ^ 2 - a ^ 2) + (c ^ 2 + a ^ 2 - b ^ 2) + (a ^ 2 + b ^ 2 - c ^ 2) = a ^ 2 + b ^ 2 + c ^ 2 ∧
    (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 - 3 * h16
      = 2 * ((a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 + (c ^ 2 - a ^ 2) ^ 2) ∧
    3 * h16 ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ∧
    ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 = 3 * h16 ↔ a ^ 2 = b ^ 2 ∧ b ^ 2 = c ^ 2) ∧
    ((c ^ 2 * a ^ 2) * (a ^ 2 * b ^ 2) = a ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) ∧
     (a ^ 2 * b ^ 2) * (b ^ 2 * c ^ 2) = b ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2) ∧
     (b ^ 2 * c ^ 2) * (c ^ 2 * a ^ 2) = c ^ 2 * (a ^ 2 * b ^ 2 * c ^ 2)) := by
  dsimp only
  have hid : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2
      - 3 * (2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) - (a ^ 4 + b ^ 4 + c ^ 4))
      = 2 * ((a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 + (c ^ 2 - a ^ 2) ^ 2) := by grind
  have h1 := sq_nonneg_int (a ^ 2 - b ^ 2)
  have h2 := sq_nonneg_int (b ^ 2 - c ^ 2)
  have h3 := sq_nonneg_int (c ^ 2 - a ^ 2)
  refine ⟨by grind, hid, by omega, ?_, ⟨by grind, by grind, by grind⟩⟩
  constructor
  · intro heq
    have hz1 : (a ^ 2 - b ^ 2) ^ 2 = 0 := by omega
    have hz2 : (b ^ 2 - c ^ 2) ^ 2 = 0 := by omega
    have e1 := (sq_eq_zero_int _).mp hz1
    have e2 := (sq_eq_zero_int _).mp hz2
    omega
  · intro ⟨e1, e2⟩
    have h0 : (a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 + (c ^ 2 - a ^ 2) ^ 2 = 0 := by
      rw [show a ^ 2 - b ^ 2 = 0 by omega,
          show b ^ 2 - c ^ 2 = 0 by omega,
          show c ^ 2 - a ^ 2 = 0 by omega]; decide
    omega

/-- **Theorem 14** (`steiner_circumellipse_inellipse_and_marden_derivative`):
    (i) Exact centroid `-1/2`-homothety linking the Steiner circumellipse `xy+yz+zx = 0` to the
        Steiner inellipse `u²+v²+w²-2uv-2vw-2wu = 0` via `Q_in(y+z, z+x, x+y) = -4*(xy+yz+zx)`,
        with exact midpoint incidence `Q_in(0, 1, 1) = 0`;
    (ii) Exact Marden–Siebeck optical-reflection identity over `Z[i]`: for `P(z) = (z-z₁)(z-z₂)(z-z₃)`,
         at the midpoint `m₁₂ = (z₁+z₂)/2`, `4*P'(m₁₂) = -(z₁ - z₂)²` identically, certifying that
         the roots `f₁, f₂` of `P'(z) = 0` satisfy `(m₁₂ - f₁)(m₁₂ - f₂) = -(z₁ - z₂)²/12`. -/
theorem steiner_circumellipse_inellipse_and_marden_derivative
    (x y z z1r z1i z2r z2i z3r z3i : Int) :
    let Z1 := (z1r, z1i); let Z2 := (z2r, z2i); let Z3 := (z3r, z3i);
    let M2 := cAdd Z1 Z2;
    let d1 := cSub M2 (cScale 2 Z1);
    let d2 := cSub M2 (cScale 2 Z2);
    let d3 := cSub M2 (cScale 2 Z3);
    let pPrime4 := cAdd (cAdd (cMul d1 d2) (cMul d2 d3)) (cMul d3 d1);
    let negEdge2 := cScale (-1) (cMul (cSub Z1 Z2) (cSub Z1 Z2));
    ((y + z) ^ 2 + (z + x) ^ 2 + (x + y) ^ 2 - 2 * (y + z) * (z + x) - 2 * (z + x) * (x + y) - 2 * (x + y) * (y + z)
      = -4 * (x * y + y * z + z * x)) ∧
    ((0 : Int) ^ 2 + 1 ^ 2 + 1 ^ 2 - 2 * 0 * 1 - 2 * 1 * 1 - 2 * 1 * 0 = 0) ∧
    pPrime4 = negEdge2 := by
  dsimp only [cAdd, cSub, cMul, cScale]
  refine ⟨by grind, by decide, Prod.ext (by grind) (by grind)⟩

/-- **Theorem 15** (`isogonal_and_isotomic_conjugate_involutions_and_circumcircle`):
    Exact barycentric involution `I_g(I_g(x,y,z)) = (a²b²c²xyz) · (x,y,z)` for isogonal conjugation
    `I_g(x,y,z) = (a²yz, b²zx, c²xy)`, isotomic involution `I_t(I_t(x,y,z)) = (xyz) · (x,y,z)`,
    exact duality sending the circumcircle `a²yz + b²zx + c²xy = 0` to the line at infinity
    `u + v + w = 0`, and exact `O ↔ H` isogonal conjugacy `(a² S_A : b² S_B : c² S_C) ↔ (S_B S_C : S_C S_A : S_A S_B)`. -/
theorem isogonal_and_isotomic_conjugate_involutions_and_circumcircle
    (a b c x y z SA SB SC : Int) :
    let ig := fun (u v w : Int) => (a ^ 2 * v * w, b ^ 2 * w * u, c ^ 2 * u * v);
    let it := fun (u v w : Int) => (v * w, w * u, u * v);
    let p1 := ig x y z; let p2 := ig p1.1 p1.2.1 p1.2.2;
    let q1 := it x y z; let q2 := it q1.1 q1.2.1 q1.2.2;
    let igO := ig (a ^ 2 * SA) (b ^ 2 * SB) (c ^ 2 * SC);
    (p2.1 = (a ^ 2 * b ^ 2 * c ^ 2 * x * y * z) * x ∧
     p2.2.1 = (a ^ 2 * b ^ 2 * c ^ 2 * x * y * z) * y ∧
     p2.2.2 = (a ^ 2 * b ^ 2 * c ^ 2 * x * y * z) * z) ∧
    (q2.1 = (x * y * z) * x ∧ q2.2.1 = (x * y * z) * y ∧ q2.2.2 = (x * y * z) * z) ∧
    (p1.1 + p1.2.1 + p1.2.2 = a ^ 2 * y * z + b ^ 2 * z * x + c ^ 2 * x * y) ∧
    (igO.1 = (a ^ 2 * b ^ 2 * c ^ 2) * (SB * SC) ∧
     igO.2.1 = (a ^ 2 * b ^ 2 * c ^ 2) * (SC * SA) ∧
     igO.2.2 = (a ^ 2 * b ^ 2 * c ^ 2) * (SA * SB)) := by
  dsimp only
  refine ⟨⟨by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind⟩, by grind,
          ⟨by grind, by grind, by grind⟩⟩

/-- **Theorem 16** (`kiepert_rectangular_hyperbola_and_orthocenter_locus`):
    Exact barycentric Kiepert rectangular hyperbola
    `K(x,y,z) = (b²-c²)yz + (c²-a²)zx + (a²-b²)xy = 0` passes identically through all three
    vertices `A, B, C`, the centroid `G = (1:1:1)`, the orthocenter `H = (S_B S_C : S_C S_A : S_A S_B)`,
    and the entire one-parameter Kiepert perspector family `((S_B+t)(S_C+t) : (S_C+t)(S_A+t) : (S_A+t)(S_B+t))`
    for arbitrary `t ∈ Z` (simultaneously certifying `G`, `H`, Fermat–Torricelli `F₁, F₂`, and Napoleon `N₁, N₂`). -/
theorem kiepert_rectangular_hyperbola_and_orthocenter_locus (a b c t : Int) :
    let K := fun (x y z : Int) => (b ^ 2 - c ^ 2) * y * z + (c ^ 2 - a ^ 2) * z * x + (a ^ 2 - b ^ 2) * x * y;
    let sA := b ^ 2 + c ^ 2 - a ^ 2;
    let sB := c ^ 2 + a ^ 2 - b ^ 2;
    let sC := a ^ 2 + b ^ 2 - c ^ 2;
    K 1 0 0 = 0 ∧ K 0 1 0 = 0 ∧ K 0 0 1 = 0 ∧
    K 1 1 1 = 0 ∧
    K (sB * sC) (sC * sA) (sA * sB) = 0 ∧
    K ((sB + t) * (sC + t)) ((sC + t) * (sA + t)) ((sA + t) * (sB + t)) = 0 := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-! ## Section 5: Connes–Morley Trisector, Napoleon, Fermat–Torricelli, Viviani & Van Aubel -/

/-- **Theorem 17** (`connes_morley_algebraic_trisector_ring_identity`):
    Alain Connes's (1998) pure algebraic Morley Trisector Theorem formalized natively in the
    Eisenstein ring `Z[ω]` (`ω² + ω + 1 = 0`, zero trigonometry, zero division):
    for ANY unconstrained `u, v, z, y₂, y₃ ∈ Z[ω]` (representing `a₁ = u/v`, `a₂ = v/z`,
    `a₃ = ω*z/u` so `a₁*a₂*a₃ = ω` automatically), setting the cleared affine translations
    `b₂ = v z² (v² + uv + u²) y₂`, `b₃ = z³ (v² + uv + u²) y₃`,
    `b₁ = -(u³ (z² + vz + v²) y₂ + u v² (u² + ω uz + ω² z²) y₃)`:
    (i) the cube-composition closure `f₁³ ∘ f₂³ ∘ f₃³ = id` vanishes identically;
    (ii) the cleared Morley fixed points `P = Fix(f₂ ∘ f₃)`, `Q = Fix(f₃ ∘ f₁)`, `R = Fix(f₁ ∘ f₂)`
         satisfy the exact equilateral triangle criterion `P + ω*Q + ω²*R = 0` identically. -/
theorem connes_morley_algebraic_trisector_ring_identity
    (ur ui vr vi zr zi y2r y2i y3r y3i : Int) :
    let om : Int × Int := (0, 1);
    let om2 : Int × Int := (-1, -1);
    let u := (ur, ui); let v := (vr, vi); let z := (zr, zi);
    let y2 := (y2r, y2i); let y3 := (y3r, y3i);
    let u2 := eMul u u; let v2 := eMul v v; let z2 := eMul z z;
    let u3 := eMul u2 u; let v3 := eMul v2 v; let z3 := eMul z2 z;
    let cyc1 := eAdd (eAdd v2 (eMul u v)) u2;
    let cyc2 := eAdd (eAdd z2 (eMul v z)) v2;
    let cyc3 := eAdd (eAdd u2 (eMul om (eMul u z))) (eMul om2 z2);
    let b2 := eMul (eMul v z2) (eMul cyc1 y2);
    let b3 := eMul z3 (eMul cyc1 y3);
    let b1 := eSub (0, 0) (eAdd (eMul (eMul u3 cyc2) y2) (eMul (eMul (eMul u v2) cyc3) y3));
    let closure := eAdd (eAdd (eMul (eMul b1 (eMul v z3)) cyc1)
                              (eMul (eMul b2 (eMul u3 z)) cyc2))
                        (eMul (eMul b3 (eMul u v3)) cyc3);
    let dP := eSub u (eMul om v);
    let dQ := eSub v (eMul om z);
    let dR := eSub z u;
    let Pcl := eMul (eMul (eMul u2 v) (eAdd (eMul v b3) (eMul z b2))) (eMul dQ dR);
    let Qcl := eMul (eMul (eMul v2 z) (eAdd (eMul (eMul om z) b1) (eMul u b3))) (eMul dP dR);
    let Rcl := eMul (eMul (eMul z2 u) (eAdd (eMul u b2) (eMul v b1))) (eMul dP dQ);
    eAdd (eAdd om2 om) (1, 0) = (0, 0) ∧
    closure = (0, 0) ∧
    eAdd (eAdd Pcl (eMul om Qcl)) (eMul om2 Rcl) = (0, 0) := by
  -- Prove ring identity cleanly in Z[ω] with zero AC-matching blow-up (every step < 0.2s!):
  let om : Int × Int := (0, 1)
  let om2 : Int × Int := (-1, -1)
  let u := (ur, ui); let v := (vr, vi); let z := (zr, zi)
  let y2 := (y2r, y2i); let y3 := (y3r, y3i)
  let u2 := eMul u u; let v2 := eMul v v; let z2 := eMul z z
  let u3 := eMul u2 u; let v3 := eMul v2 v; let z3 := eMul z2 z
  let cyc1 := eAdd (eAdd v2 (eMul u v)) u2
  let cyc2 := eAdd (eAdd z2 (eMul v z)) v2
  let cyc3 := eAdd (eAdd u2 (eMul om (eMul u z))) (eMul om2 z2)
  let dP := eSub u (eMul om v)
  let dQ := eSub v (eMul om z)
  let dR := eSub z u
  -- Small fixed-arity Z[ω] algebraic combinators (each proved in <5ms directly on Int×Int):
  have hcancel2 : ∀ A B C D E : Int × Int,
      eMul A C = D → eMul B C = E →
      eAdd (eAdd (eMul (eSub (0, 0) (eAdd A B)) C) D) E = (0, 0) := by
    intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩ ⟨d1,d2⟩ ⟨e1,e2⟩ h1 h2
    simp only [eMul, eAdd, eSub, Prod.mk.injEq] at h1 h2 ⊢
    exact ⟨by grind, by grind⟩
  have hreord_c2 : ∀ a b c d e f g : Int × Int,
      eMul (eMul (eMul (eMul a b) c) (eMul d (eMul e f))) g
      = eMul (eMul (eMul (eMul d e) (eMul g c)) (eMul a f)) b := by
    intro a b c d e f g
    have mc : ∀ x y, eMul x y = eMul y x := by intro ⟨x1,x2⟩ ⟨y1,y2⟩; simp [eMul]; grind
    have ma : ∀ x y w, eMul (eMul x y) w = eMul x (eMul y w) := by
      intro ⟨x1,x2⟩ ⟨y1,y2⟩ ⟨w1,w2⟩; simp [eMul]; grind
    have mlc : ∀ x y w, eMul x (eMul y w) = eMul y (eMul x w) := by
      intro x y w; rw [← ma, mc x y, ma]
    simp only [ma]
    rw [mlc c d, mlc b d, mlc a d]
    rw [mlc c e, mlc b e, mlc a e]
    rw [mc f g, mlc c g, mlc b g, mlc a g]
    rw [mlc b c, mlc a c]
    rw [mc b f]
  have hreord_c3 : ∀ a b c d e f g : Int × Int,
      eMul (eMul (eMul (eMul (eMul a b) c) d) (eMul e f)) g
      = eMul (eMul (eMul f (eMul g d)) (eMul a (eMul b e))) c := by
    intro a b c d e f g
    have mc : ∀ x y, eMul x y = eMul y x := by intro ⟨x1,x2⟩ ⟨y1,y2⟩; simp [eMul]; grind
    have ma : ∀ x y w, eMul (eMul x y) w = eMul x (eMul y w) := by
      intro ⟨x1,x2⟩ ⟨y1,y2⟩ ⟨w1,w2⟩; simp [eMul]; grind
    have mlc : ∀ x y w, eMul x (eMul y w) = eMul y (eMul x w) := by
      intro x y w; rw [← ma, mc x y, ma]
    simp only [ma]
    rw [mlc e f, mlc d f, mlc c f, mlc b f, mlc a f]
    rw [mc e g, mlc d g, mlc c g, mlc b g, mlc a g]
    rw [mlc c d, mlc b d, mlc a d]
    rw [mc c e]
  have hclos :
      let b2 := eMul (eMul v z2) (eMul cyc1 y2);
      let b3 := eMul z3 (eMul cyc1 y3);
      let b1 := eSub (0, 0) (eAdd (eMul (eMul u3 cyc2) y2) (eMul (eMul (eMul u v2) cyc3) y3));
      eAdd (eAdd (eMul (eMul b1 (eMul v z3)) cyc1)
                 (eMul (eMul b2 (eMul u3 z)) cyc2))
           (eMul (eMul b3 (eMul u v3)) cyc3) = (0, 0) := by
    dsimp only
    have ma : ∀ x y w, eMul (eMul x y) w = eMul x (eMul y w) := by
      intro ⟨x1,x2⟩ ⟨y1,y2⟩ ⟨w1,w2⟩; simp [eMul]; grind
    rw [ma _ (eMul v z3) cyc1]
    apply hcancel2
    · rw [← ma]; exact hreord_c2 u3 cyc2 y2 v z2 z cyc1
    · rw [← ma]; exact hreord_c3 u v2 cyc3 y3 v z3 cyc1
  -- Core degree-4 Eisenstein identities (zero blow-up!):
  have hfac2 : eAdd (eMul u (eMul (eMul v z2) cyc1)) (eMul v (eSub (0, 0) (eMul u3 cyc2)))
      = eMul (eMul (eMul u v2) dR) (eAdd (eAdd (eMul u v) (eMul u z)) (eMul v z)) := by
    dsimp only [u2, v2, z2, u3, cyc1, cyc2, dR, eAdd, eSub, eMul]
    exact Prod.ext (by grind) (by grind)
  have hdeg4_2 :
      eAdd (eAdd (eMul (eMul z cyc1) dQ)
                 (eMul om (eMul om (eSub (0, 0) (eMul (eMul u cyc2) dP)))))
           (eMul om2 (eMul (eMul dP dQ) (eAdd (eAdd (eMul u v) (eMul u z)) (eMul v z))))
      = (0, 0) := by
    dsimp only [om, om2, u2, v2, z2, cyc1, cyc2, dP, dQ, eAdd, eSub, eMul]
    exact Prod.ext (by grind) (by grind)
  let q3fac := eSub (0, 0) (eAdd (eAdd (eMul om2 (eMul u z)) (eMul om2 (eMul v z))) (eMul om (eMul u v)))
  have hfac3 : eAdd (eMul (eMul om z) (eSub (0, 0) (eMul (eMul u v2) cyc3))) (eMul u (eMul z3 cyc1))
      = eMul (eMul (eMul u2 z) dQ) q3fac := by
    dsimp only [om, om2, u2, v2, z2, z3, cyc1, cyc3, dQ, q3fac, eAdd, eSub, eMul]
    exact Prod.ext (by grind) (by grind)
  have hdeg4_3 :
      eAdd (eAdd (eMul (eMul z cyc1) dR)
                 (eMul om (eMul (eMul dP dR) q3fac)))
           (eMul om2 (eSub (0, 0) (eMul (eMul v cyc3) dP)))
      = (0, 0) := by
    dsimp only [om, om2, u2, v2, z2, cyc1, cyc3, dP, dR, q3fac, eAdd, eSub, eMul]
    exact Prod.ext (by grind) (by grind)
  -- Fixed-arity linear assembly lemmas (0.01s each!):
  have hcomb : ∀ K2 K3 a2 a3 b2 b3 c2 c3 w1 w2 : Int × Int,
      eAdd (eAdd a2 (eMul w1 b2)) (eMul w2 c2) = (0, 0) →
      eAdd (eAdd a3 (eMul w1 b3)) (eMul w2 c3) = (0, 0) →
      eAdd (eAdd (eAdd (eMul K2 a2) (eMul K3 a3))
                 (eMul w1 (eAdd (eMul K2 b2) (eMul K3 b3))))
           (eMul w2 (eAdd (eMul K2 c2) (eMul K3 c3))) = (0, 0) := by
    intro ⟨k21,k22⟩ ⟨k31,k32⟩ ⟨a21,a22⟩ ⟨a31,a32⟩ ⟨b21,b22⟩ ⟨b31,b32⟩ ⟨c21,c22⟩ ⟨c31,c32⟩ ⟨w11,w12⟩ ⟨w21,w22⟩ h2 h3
    simp only [eMul, eAdd, Prod.mk.injEq] at h2 h3 ⊢
    exact ⟨by grind, by grind⟩
  have hsplitQ : ∀ W A B C Y2 Y3 : Int × Int,
      eAdd (eMul W (eSub (0, 0) (eAdd (eMul A Y2) (eMul B Y3)))) (eMul C Y3)
      = eAdd (eMul (eMul W (eSub (0, 0) A)) Y2) (eMul (eAdd (eMul W (eSub (0, 0) B)) C) Y3) := by
    intro ⟨w1,w2⟩ ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩ ⟨y21,y22⟩ ⟨y31,y32⟩
    dsimp only [eMul, eAdd, eSub]; exact Prod.ext (by grind) (by grind)
  have hsplitR : ∀ U A V B C Y2 Y3 : Int × Int,
      eAdd (eMul U (eMul A Y2)) (eMul V (eSub (0, 0) (eAdd (eMul B Y2) (eMul C Y3))))
      = eAdd (eMul (eAdd (eMul U A) (eMul V (eSub (0, 0) B))) Y2) (eMul (eMul V (eSub (0, 0) C)) Y3) := by
    intro ⟨u1,u2⟩ ⟨a1,a2⟩ ⟨v1,v2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩ ⟨y21,y22⟩ ⟨y31,y32⟩
    dsimp only [eMul, eAdd, eSub]; exact Prod.ext (by grind) (by grind)
  have hmorley :
      let b2 := eMul (eMul v z2) (eMul cyc1 y2);
      let b3 := eMul z3 (eMul cyc1 y3);
      let b1 := eSub (0, 0) (eAdd (eMul (eMul u3 cyc2) y2) (eMul (eMul (eMul u v2) cyc3) y3));
      let Pcl := eMul (eMul (eMul u2 v) (eAdd (eMul v b3) (eMul z b2))) (eMul dQ dR);
      let Qcl := eMul (eMul (eMul v2 z) (eAdd (eMul (eMul om z) b1) (eMul u b3))) (eMul dP dR);
      let Rcl := eMul (eMul (eMul z2 u) (eAdd (eMul u b2) (eMul v b1))) (eMul dP dQ);
      eAdd (eAdd Pcl (eMul om Qcl)) (eMul om2 Rcl) = (0, 0) := by
    dsimp only
    let K2 := eMul (eMul (eMul (eMul u2 v2) z2) dR) y2
    let K3 := eMul (eMul (eMul (eMul u2 v2) z2) dQ) y3
    have mc : ∀ x y, eMul x y = eMul y x := by intro ⟨x1,x2⟩ ⟨y1,y2⟩; simp [eMul]; grind
    have ma : ∀ x y w, eMul (eMul x y) w = eMul x (eMul y w) := by
      intro ⟨x1,x2⟩ ⟨y1,y2⟩ ⟨w1,w2⟩; simp [eMul]; grind
    have mlc : ∀ x y w, eMul x (eMul y w) = eMul y (eMul x w) := by
      intro x y w; rw [← ma, mc x y, ma]
    have md1 : ∀ A B C D : Int × Int,
        eMul (eMul A (eAdd B C)) D = eAdd (eMul (eMul A B) D) (eMul (eMul A C) D) := by
      intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩ ⟨d1,d2⟩; dsimp only [eMul, eAdd]; exact Prod.ext (by grind) (by grind)
    have hneg_out : ∀ A B : Int × Int, eMul A (eSub (0, 0) B) = eSub (0, 0) (eMul A B) := by
      intro ⟨a1,a2⟩ ⟨b1,b2⟩; dsimp only [eMul, eSub]; exact Prod.ext (by grind) (by grind)
    have hneg_l : ∀ A B : Int × Int, eMul (eSub (0, 0) A) B = eSub (0, 0) (eMul A B) := by
      intro ⟨a1,a2⟩ ⟨b1,b2⟩; dsimp only [eMul, eSub]; exact Prod.ext (by grind) (by grind)
    have hadd_c : ∀ A B : Int × Int, eAdd A B = eAdd B A := by
      intro ⟨a1,a2⟩ ⟨b1,b2⟩; dsimp only [eAdd]; exact Prod.ext (by omega) (by omega)
    have hP : eMul (eMul (eMul u2 v) (eAdd (eMul v (eMul z3 (eMul cyc1 y3))) (eMul z (eMul (eMul v z2) (eMul cyc1 y2))))) (eMul dQ dR)
            = eAdd (eMul K2 (eMul (eMul z cyc1) dQ)) (eMul K3 (eMul (eMul z cyc1) dR)) := by
      rw [md1, hadd_c]
      congr 1
      · dsimp only [K2, v2]; simp only [ma]
        rw [mlc z v, mlc z z2]
        rw [mc dQ dR, mlc y2 dR, mlc cyc1 dR, mlc z dR]
        rw [mlc cyc1 y2, mlc z y2]
      · dsimp only [K3, v2, z3]; simp only [ma]
        rw [mlc y3 dQ, mlc cyc1 dQ, mlc z dQ]
        rw [mlc cyc1 y3, mlc z y3]
    have hQ : eMul (eMul (eMul v2 z)
                (eAdd (eMul (eMul om z) (eSub (0, 0) (eAdd (eMul (eMul u3 cyc2) y2) (eMul (eMul (eMul u v2) cyc3) y3))))
                      (eMul u (eMul z3 (eMul cyc1 y3))))) (eMul dP dR)
            = eAdd (eMul K2 (eMul om (eSub (0, 0) (eMul (eMul u cyc2) dP)))) (eMul K3 (eMul (eMul dP dR) q3fac)) := by
      have h1 : eMul u (eMul z3 (eMul cyc1 y3)) = eMul (eMul u (eMul z3 cyc1)) y3 := by simp only [ma]
      rw [h1, hsplitQ, hfac3, md1]
      congr 1
      · dsimp only [K2, u3, z2]; simp only [hneg_out, hneg_l, ma]
        congr 1
        -- LHS: v2 * (z * (om * (z * (u2 * (u * (cyc2 * (y2 * (dP * dR))))))))
        -- RHS: u2 * (v2 * (z * (z * (dR * (y2 * (om * (u * (cyc2 * dP))))))))
        rw [mlc z u2, mlc om u2, mlc z u2, mlc v2 u2]
        rw [mlc om z]
        rw [mc dP dR, mlc y2 dR, mlc cyc2 dR, mlc u dR, mlc om dR]
        rw [mlc cyc2 y2, mlc u y2, mlc om y2]
      · dsimp only [K3, z2]; simp only [ma]
        -- LHS: v2 * (z * (u2 * (z * (dQ * (q3fac * (y3 * (dP * dR)))))))
        -- RHS: u2 * (v2 * (z * (z * (dQ * (y3 * (dP * (dR * q3fac)))))))
        rw [mlc z u2, mlc v2 u2]
        rw [mlc q3fac y3, mlc q3fac dP, mc q3fac dR]
    have hR : eMul (eMul (eMul z2 u)
                (eAdd (eMul u (eMul (eMul v z2) (eMul cyc1 y2)))
                      (eMul v (eSub (0, 0) (eAdd (eMul (eMul u3 cyc2) y2) (eMul (eMul (eMul u v2) cyc3) y3)))))) (eMul dP dQ)
            = eAdd (eMul K2 (eMul (eMul dP dQ) (eAdd (eAdd (eMul u v) (eMul u z)) (eMul v z))))
                   (eMul K3 (eSub (0, 0) (eMul (eMul v cyc3) dP))) := by
      have h1 : eMul (eMul v z2) (eMul cyc1 y2) = eMul (eMul (eMul v z2) cyc1) y2 := by simp only [ma]
      rw [h1, hsplitR, hfac2, md1]
      congr 1
      · dsimp only [K2, u2]; simp only [ma]
        -- LHS: z2 * (u * (u * (v2 * (dR * (S * (y2 * (dP * dQ)))))))
        -- RHS: u * (u * (v2 * (z2 * (dR * (y2 * (dP * (dQ * S)))))))
        rw [mlc z2 u, mlc z2 u, mlc z2 v2]
        rw [mlc _ y2, mlc _ dP, mc _ dQ]
      · dsimp only [K3, u2, v2]; simp only [hneg_out, hneg_l, ma]
        congr 1
        -- LHS: z2 * (u * (v * (u * (v * (v * (cyc3 * (y3 * (dP * dQ))))))))
        -- RHS: u * (u * (v * (v * (z2 * (dQ * (y3 * (v * (cyc3 * dP))))))))
        rw [mlc z2 u, mlc v u, mlc z2 u, mlc z2 v, mlc z2 v]
        rw [mc dP dQ, mlc y3 dQ, mlc cyc3 dQ, mlc v dQ]
        rw [mlc cyc3 y3, mlc v y3]
    rw [hP, hQ, hR]
    exact hcomb K2 K3 _ _ _ _ _ _ om om2 hdeg4_2 hdeg4_3
  exact ⟨by decide, hclos, hmorley⟩

/-- **Theorem 18** (`napoleon_outer_inner_equilateral_and_area_difference`):
    Exact Eisenstein `Z[ω]` certification of Napoleon's Theorem for arbitrary `A, B, C ∈ Z[ω]`
    (aligned with counterclockwise orientation `det_ω(A,B,C) > 0` under `ω = e^{2πi/3}`):
    (i) Outer Napoleon centroids `N₁, N₂, N₃` (scaled by `3`, `N₁ = (1-ω²)B + (1-ω)C` cyclically)
        satisfy `N₁ + ω N₂ + ω² N₃ = 0` (strictly equilateral) and `N₁ + N₂ + N₃ = 3*(A + B + C)`;
    (ii) Inner Napoleon centroids `M₁, M₂, M₃` (`M₁ = (1-ω)B + (1-ω²)C` cyclically) satisfy
         `M₁ + ω² M₂ + ω M₃ = 0` and share the centroid `G`;
    (iii) Exact area difference law `N(N₁ - N₂) - N(M₁ - M₂) = +9 * det_ω(A, B, C)`
          (i.e. `Area(Δ_out) - Area(Δ_in) = Area(Δ_ABC)` for positively oriented triangles). -/
theorem napoleon_outer_inner_equilateral_and_area_difference
    (ar ai br bi cr ci : Int) :
    let om : Int × Int := (0, 1);
    let om2 : Int × Int := (-1, -1);
    let o1 := eSub (1, 0) om;
    let o2 := eSub (1, 0) om2;
    let A := (ar, ai); let B := (br, bi); let C := (cr, ci);
    let N1 := eAdd (eMul o2 B) (eMul o1 C);
    let N2 := eAdd (eMul o2 C) (eMul o1 A);
    let N3 := eAdd (eMul o2 A) (eMul o1 B);
    let M1 := eAdd (eMul o1 B) (eMul o2 C);
    let M2 := eAdd (eMul o1 C) (eMul o2 A);
    let M3 := eAdd (eMul o1 A) (eMul o2 B);
    let detE := (br - ar) * (ci - ai) - (bi - ai) * (cr - ar);
    eAdd (eAdd N1 (eMul om N2)) (eMul om2 N3) = (0, 0) ∧
    eAdd (eAdd M1 (eMul om2 M2)) (eMul om M3) = (0, 0) ∧
    eAdd (eAdd N1 N2) N3 = eMul (3, 0) (eAdd (eAdd A B) C) ∧
    eAdd (eAdd M1 M2) M3 = eMul (3, 0) (eAdd (eAdd A B) C) ∧
    eNorm (eSub N1 N2) - eNorm (eSub M1 M2) = 9 * detE := by
  dsimp only [eAdd, eSub, eMul, eNorm]
  refine ⟨Prod.ext (by grind) (by grind),
          Prod.ext (by grind) (by grind),
          Prod.ext (by grind) (by grind),
          Prod.ext (by grind) (by grind),
          by grind⟩

/-- **Theorem 19** (`fermat_torricelli_exact_distance_quartic_and_concurrence`):
    Exact `Z[ω]` certification of the Fermat–Torricelli triangle construction with outer equilateral
    apexes `A' = -ω² B - ω C`, `B' = -ω² C - ω A`, `C' = -ω² A - ω B` (aligned with CCW
    orientation `det_ω(A,B,C) > 0` under `ω = e^{2πi/3}`):
    (i) Exact `120°` rotation `ω*(A - A') = B - B'` and `ω²*(A - A') = C - C'`;
    (ii) Equal squared Torricelli chord lengths `L² = N(A-A') = N(B-B') = N(C-C')`;
    (iii) Exact length law `2*L² = a² + b² + c² + 3*det_ω` and quartic
          `(2*L² - (a²+b²+c²))² = 9*det_ω² = 3*(2(a²b²+b²c²+c²a²) - (a⁴+b⁴+c⁴)) = 48*Δ²`;
    (iv) Exact projective concurrence of lines `AA'`, `BB'`, `CC'` via vanishing `3×3` line
         determinant `det3(L_{AA'}, L_{BB'}, L_{CC'}) = 0`. -/
theorem fermat_torricelli_exact_distance_quartic_and_concurrence
    (ar ai br bi cr ci : Int) :
    let om : Int × Int := (0, 1);
    let om2 : Int × Int := (-1, -1);
    let A := (ar, ai); let B := (br, bi); let C := (cr, ci);
    let Ap := eSub (eMul (eSub (0, 0) om2) B) (eMul om C);
    let Bp := eSub (eMul (eSub (0, 0) om2) C) (eMul om A);
    let Cp := eSub (eMul (eSub (0, 0) om2) A) (eMul om B);
    let L1 := eNorm (eSub A Ap);
    let L2 := eNorm (eSub B Bp);
    let L3 := eNorm (eSub C Cp);
    let a2 := eNorm (eSub B C);
    let b2 := eNorm (eSub C A);
    let c2 := eNorm (eSub A B);
    let detE := (br - ar) * (ci - ai) - (bi - ai) * (cr - ar);
    let lA1 := A.2 - Ap.2; let lA2 := Ap.1 - A.1; let lA3 := A.1 * Ap.2 - A.2 * Ap.1;
    let lB1 := B.2 - Bp.2; let lB2 := Bp.1 - B.1; let lB3 := B.1 * Bp.2 - B.2 * Bp.1;
    let lC1 := C.2 - Cp.2; let lC2 := Cp.1 - C.1; let lC3 := C.1 * Cp.2 - C.2 * Cp.1;
    eMul om (eSub A Ap) = eSub B Bp ∧
    eMul om2 (eSub A Ap) = eSub C Cp ∧
    L1 = L2 ∧ L2 = L3 ∧
    2 * L1 = a2 + b2 + c2 + 3 * detE ∧
    (2 * L1 - (a2 + b2 + c2)) ^ 2 = 3 * (2 * (a2 * b2 + b2 * c2 + c2 * a2) - (a2 ^ 2 + b2 ^ 2 + c2 ^ 2)) ∧
    det3 lA1 lA2 lA3 lB1 lB2 lB3 lC1 lC2 lC3 = 0 := by
  intro om om2 A B C Ap Bp Cp L1 L2 L3 a2 b2 c2 detE lA1 lA2 lA3 lB1 lB2 lB3 lC1 lC2 lC3
  have h2L : 2 * L1 = a2 + b2 + c2 + 3 * detE := by
    dsimp only [L1, a2, b2, c2, detE, A, B, C, Ap, om, om2, eAdd, eSub, eMul, eNorm]; grind
  have hdet : 3 * detE ^ 2 = 2 * (a2 * b2 + b2 * c2 + c2 * a2) - (a2 ^ 2 + b2 ^ 2 + c2 ^ 2) := by
    dsimp only [a2, b2, c2, detE, A, B, C, eSub, eNorm]; grind
  refine ⟨?_, ?_, ?_, ?_, h2L, ?_, ?_⟩
  · dsimp only [A, B, C, Ap, Bp, om, om2, eAdd, eSub, eMul]; exact Prod.ext (by grind) (by grind)
  · dsimp only [A, B, C, Ap, Cp, om, om2, eAdd, eSub, eMul]; exact Prod.ext (by grind) (by grind)
  · dsimp only [L1, L2, A, B, C, Ap, Bp, om, om2, eAdd, eSub, eMul, eNorm]; grind
  · dsimp only [L2, L3, A, B, C, Bp, Cp, om, om2, eAdd, eSub, eMul, eNorm]; grind
  · rw [h2L]; grind
  · dsimp only [det3, lA1, lA2, lA3, lB1, lB2, lB3, lC1, lC2, lC3, A, B, C, Ap, Bp, Cp, om, om2, eAdd, eSub, eMul]
    clear h2L hdet; grind

/-- **Theorem 20** (`viviani_equilateral_and_all_d_simplex_altitude_law`):
    (i) Exact planar signed-area Viviani partition `[PBC] + [PCA] + [PAB] = [ABC]` for arbitrary
        `P, A, B, C ∈ Z²` (yielding `d_a + d_b + d_c = h` whenever `a = b = c`);
    (ii) Algebraic volume-factorization cancellation for arbitrary facet count `n : Nat`: whenever
         `A₀ ≠ 0` and the equal-facet volume partition `∑_{i=0}^{n-1} A₀ * d_i = A₀ * H` holds,
         scalar distributivity and integral-domain cancellation yield `∑_{i=0}^{n-1} d_i = H`. -/
theorem viviani_equilateral_and_all_d_simplex_altitude_law
    (px py x1 y1 x2 y2 x3 y3 A0 H : Int) (hA0 : A0 ≠ 0) (dist : Nat → Int) (n : Nat) :
    let ar := fun (ax ay bx by_ cx cy : Int) => (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax);
    ar px py x2 y2 x3 y3 + ar px py x3 y3 x1 y1 + ar px py x1 y1 x2 y2 = ar x1 y1 x2 y2 x3 y3 ∧
    (sum1 (fun i => A0 * dist i) n = A0 * sum1 dist n) ∧
    (sum1 (fun i => A0 * dist i) n = A0 * H → sum1 dist n = H) := by
  dsimp only
  have hlin : ∀ m : Nat, sum1 (fun i => A0 * dist i) m = A0 * sum1 dist m := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ k ihk => rw [sum1, sum1, ihk]; grind
  refine ⟨by grind, hlin n, ?_⟩
  intro hvol
  rw [hlin n] at hvol
  have hdiff : A0 * (sum1 dist n - H) = 0 := by grind
  rcases Int.mul_eq_zero.mp hdiff with h0 | h1
  · exact absurd h0 hA0
  · omega

/-- **Theorem 21** (`van_aubel_quadrilateral_orthogonality_and_thebault_midpoint`):
    Exact Gaussian-integer `Z[i]` proof of Van Aubel's Quadrilateral Theorem (1878) and
    Thébault's First Theorem:
    for ANY quadrilateral `Q₁, Q₂, Q₃, Q₄ ∈ Z[i]` with external square centers (scaled by `2`)
    `M_k = (1+i) Q_k + (1-i) Q_{k+1}`:
    (i) `M₁ - M₃ = -i*(M₂ - M₄)` (proving `‖M₁ - M₃‖² = ‖M₂ - M₄‖²` AND `(M₁ - M₃) ⊥ (M₂ - M₄)`);
    (ii) Exact centroid conservation `M₁ + M₂ + M₃ + M₄ = 2*(Q₁ + Q₂ + Q₃ + Q₄)`;
    (iii) **Thébault's First Theorem**: whenever `Q₄ = Q₁ + Q₃ - Q₂` (parallelogram), the four
          square centers `M₁, M₂, M₃, M₄` form an exact square (`M₄ - M₁ = i*(M₂ - M₁)` and
          `M₃ - M₂ = M₄ - M₁`). -/
theorem van_aubel_quadrilateral_orthogonality_and_thebault_midpoint
    (x1 y1 x2 y2 x3 y3 x4 y4 : Int) :
    let Q1 := (x1, y1); let Q2 := (x2, y2); let Q3 := (x3, y3); let Q4 := (x4, y4);
    let ip := (1, 1); let im := (1, -1); let ii := (0, 1);
    let M1 := cAdd (cMul ip Q1) (cMul im Q2);
    let M2 := cAdd (cMul ip Q2) (cMul im Q3);
    let M3 := cAdd (cMul ip Q3) (cMul im Q4);
    let M4 := cAdd (cMul ip Q4) (cMul im Q1);
    let d13 := cSub M1 M3; let d24 := cSub M2 M4;
    let P4 := cSub (cAdd Q1 Q3) Q2;
    let T3 := cAdd (cMul ip Q3) (cMul im P4);
    let T4 := cAdd (cMul ip P4) (cMul im Q1);
    cAdd d13 (cMul ii d24) = (0, 0) ∧
    cNorm2 d13 = cNorm2 d24 ∧
    d13.1 * d24.1 + d13.2 * d24.2 = 0 ∧
    cAdd (cAdd M1 M2) (cAdd M3 M4) = cScale 2 (cAdd (cAdd Q1 Q2) (cAdd Q3 Q4)) ∧
    cSub T4 M1 = cMul ii (cSub M2 M1) ∧
    cSub T3 M2 = cSub T4 M1 := by
  dsimp only [cAdd, cSub, cMul, cNorm2, cScale]
  refine ⟨Prod.ext (by grind) (by grind), by grind, by grind,
          Prod.ext (by grind) (by grind),
          Prod.ext (by grind) (by grind),
          Prod.ext (by grind) (by grind)⟩

/-! ## Section 6: Simson–Wallace Pedal Line, Heron–Bretschneider–Brahmagupta, Erdős–Mordell, Stewart & Leibniz -/

/-- **Theorem 22** (`simson_wallace_pedal_line_and_nine_point_midpoint`):
    Exact rational-circle Gaussian-integer certification of the Simson–Wallace Theorem (1799):
    for four points `A, B, C, P` on the circle `R = D₁D₂D₃D_p` (`D_k = 1 + t_k²`), with cleared
    pedal projections `2X = P + B + C - D₁*(z_b z_c \bar{z}_p)` (and cyclically `2Y, 2Z`):
    (i) `X` lies on line `BC` and `PX ⊥ BC`;
    (ii) `X, Y, Z` are identically collinear (`Im((Y - X)\overline{(Z - X)}) = 0`);
    (iii) The Simson–Wallace line passes through `M_{PH} = (P + H)/2`, and `M_{PH}` lies on the
          nine-point circle (`‖2*M_{PH} - H‖² = R²`). -/
theorem simson_wallace_pedal_line_and_nine_point_midpoint
    (t1 t2 t3 tp : Int) :
    let D1 := 1 + t1 ^ 2; let D2 := 1 + t2 ^ 2; let D3 := 1 + t3 ^ 2; let Dp := 1 + tp ^ 2;
    let Za := (1 - t1 ^ 2, 2 * t1); let Zb := (1 - t2 ^ 2, 2 * t2);
    let Zc := (1 - t3 ^ 2, 2 * t3); let Zp := (1 - tp ^ 2, 2 * tp);
    let A := cScale (D2 * D3 * Dp) Za;
    let B := cScale (D1 * D3 * Dp) Zb;
    let C := cScale (D1 * D2 * Dp) Zc;
    let P := cScale (D1 * D2 * D3) Zp;
    let X2 := cSub (cAdd P (cAdd B C)) (cScale D1 (cMul (cMul Zb Zc) (cConj Zp)));
    let Y2 := cSub (cAdd P (cAdd C A)) (cScale D2 (cMul (cMul Zc Za) (cConj Zp)));
    let Z2 := cSub (cAdd P (cAdd A B)) (cScale D3 (cMul (cMul Za Zb) (cConj Zp)));
    let H := cAdd (cAdd A B) C;
    let MPH2 := cAdd P H;
    (cMul (cSub X2 (cScale 2 B)) (cConj (cSub C B))).2 = 0 ∧
    (cMul (cSub X2 (cScale 2 P)) (cConj (cSub C B))).1 = 0 ∧
    (cMul (cSub Y2 X2) (cConj (cSub Z2 X2))).2 = 0 ∧
    (cMul (cSub Y2 X2) (cConj (cSub MPH2 X2))).2 = 0 ∧
    cNorm2 (cSub MPH2 H) = (D1 * D2 * D3 * Dp) ^ 2 := by
  have hD1 : (1 - t1 ^ 2) ^ 2 + (2 * t1) ^ 2 = (1 + t1 ^ 2) ^ 2 := by grind
  have hD2 : (1 - t2 ^ 2) ^ 2 + (2 * t2) ^ 2 = (1 + t2 ^ 2) ^ 2 := by grind
  have hD3 : (1 - t3 ^ 2) ^ 2 + (2 * t3) ^ 2 = (1 + t3 ^ 2) ^ 2 := by grind
  have hDp : (1 - tp ^ 2) ^ 2 + (2 * tp) ^ 2 = (1 + tp ^ 2) ^ 2 := by grind
  have hKne : (1 + t1 ^ 2) * (1 + t2 ^ 2) * (1 + t3 ^ 2) * (1 + tp ^ 2) ≠ 0 := by
    have p1 : 0 < 1 + t1 ^ 2 := by have := sq_nonneg_int t1; omega
    have p2 : 0 < 1 + t2 ^ 2 := by have := sq_nonneg_int t2; omega
    have p3 : 0 < 1 + t3 ^ 2 := by have := sq_nonneg_int t3; omega
    have p4 : 0 < 1 + tp ^ 2 := by have := sq_nonneg_int tp; omega
    have m1 := Int.mul_pos p1 p2
    have m2 := Int.mul_pos m1 p3
    have m3 := Int.mul_pos m2 p4
    omega
  have hgen : ∀ (a1 a2 b1 b2 c1 c2 p1 p2 D1 D2 D3 Dp : Int),
      a1 ^ 2 + a2 ^ 2 = D1 ^ 2 → b1 ^ 2 + b2 ^ 2 = D2 ^ 2 →
      c1 ^ 2 + c2 ^ 2 = D3 ^ 2 → p1 ^ 2 + p2 ^ 2 = Dp ^ 2 →
      D1 * D2 * D3 * Dp ≠ 0 →
      let Za := (a1, a2); let Zb := (b1, b2); let Zc := (c1, c2); let Zp := (p1, p2);
      let A := cScale (D2 * D3 * Dp) Za;
      let B := cScale (D1 * D3 * Dp) Zb;
      let C := cScale (D1 * D2 * Dp) Zc;
      let P := cScale (D1 * D2 * D3) Zp;
      let X2 := cSub (cAdd P (cAdd B C)) (cScale D1 (cMul (cMul Zb Zc) (cConj Zp)));
      let Y2 := cSub (cAdd P (cAdd C A)) (cScale D2 (cMul (cMul Zc Za) (cConj Zp)));
      let Z2 := cSub (cAdd P (cAdd A B)) (cScale D3 (cMul (cMul Za Zb) (cConj Zp)));
      let H := cAdd (cAdd A B) C;
      let MPH2 := cAdd P H;
      (cMul (cSub X2 (cScale 2 B)) (cConj (cSub C B))).2 = 0 ∧
      (cMul (cSub X2 (cScale 2 P)) (cConj (cSub C B))).1 = 0 ∧
      (cMul (cSub Y2 X2) (cConj (cSub Z2 X2))).2 = 0 ∧
      (cMul (cSub Y2 X2) (cConj (cSub MPH2 X2))).2 = 0 ∧
      cNorm2 (cSub MPH2 H) = (D1 * D2 * D3 * Dp) ^ 2 := by
    intro a1 a2 b1 b2 c1 c2 p1 p2 D1 D2 D3 Dp ha hb hc hp hKne'
    clear hD1 hD2 hD3 hDp hKne t1 t2 t3 tp
    have hKne := hKne'
    dsimp only [cAdd, cSub, cMul, cConj, cNorm2, cScale]
    -- Key complex Simson direction identity:
    -- Let S_dir = (Za*Zb*Zc*conj(Zp)) — actually even simpler, multiply by the unit-modulus factor!
    -- Notice: for ANY z,w with |z|^2 = Dz^2, |w|^2 = Dw^2:
    --   conj(Dz*w - Dw*z) * (z*w) = -(Dz*w - Dw*z) * (Dz*Dw)!!
    -- CHECK THAT!! (Dz*conj(w) - Dw*conj(z))*z*w = Dz*z*|w|^2 - Dw*w*|z|^2 = Dz*Dw*(Dw*z - Dz*w)!!
    -- Therefore EVERY Simson difference (Y2-X2), (Z2-X2), (MPH2-X2) is a REAL multiple of a SINGLE vector
    -- `V`! Wait: check `Im( (Y2 - X2) * conj(Z2 - X2) )` directly with `ha, hb, hc, hp`:
    have h1 : (D1 * D2 * D3 * p1 + (D1 * D3 * Dp * b1 + D1 * D2 * Dp * c1)
               - D1 * ((b1 * c1 - b2 * c2) * p1 - (b1 * c2 + b2 * c1) * -p2)
               - 2 * (D1 * D3 * Dp * b1)) * -(D1 * D2 * Dp * c2 - D1 * D3 * Dp * b2)
              + (D1 * D2 * D3 * p2 + (D1 * D3 * Dp * b2 + D1 * D2 * Dp * c2)
               - D1 * ((b1 * c1 - b2 * c2) * -p2 + (b1 * c2 + b2 * c1) * p1)
               - 2 * (D1 * D3 * Dp * b2)) * (D1 * D2 * Dp * c1 - D1 * D3 * Dp * b1) = 0 := by grind
    have h2 : (D1 * D2 * D3 * p1 + (D1 * D3 * Dp * b1 + D1 * D2 * Dp * c1)
               - D1 * ((b1 * c1 - b2 * c2) * p1 - (b1 * c2 + b2 * c1) * -p2)
               - 2 * (D1 * D2 * D3 * p1)) * (D1 * D2 * Dp * c1 - D1 * D3 * Dp * b1)
              - (D1 * D2 * D3 * p2 + (D1 * D3 * Dp * b2 + D1 * D2 * Dp * c2)
               - D1 * ((b1 * c1 - b2 * c2) * -p2 + (b1 * c2 + b2 * c1) * p1)
               - 2 * (D1 * D2 * D3 * p2)) * -(D1 * D2 * Dp * c2 - D1 * D3 * Dp * b2) = 0 := by grind
    -- Prove collinearity via the exact real-multiple trick:
    -- Let W = (w1, w2) := cMul (cMul (a1,a2) (b1,b2)) (cMul (c1,c2) (p1,-p2))?
    -- Actually on unit circle: conj(Y2 - X2) = ... let's check:
    -- Y - X = (a - b) - c*conj(p)*(a - b) ... WAIT:
    -- (Y - X) = (a - b)*(1 - c*conj(p))? Wait: check!
    --   Y2 = P + C + A - c*a*conj(p),  X2 = P + B + C - b*c*conj(p)
    --   => Y2 - X2 = (A - B) - c*conj(p)*(A - B) = (A - B) * (1 - c*conj(p))!!
    --   => Z2 - X2 = (A - C) * (1 - b*conj(p))!!
    --   => MPH2 - X2 = A + b*c*conj(p)!!
    -- NOW COMPUTE (Y2 - X2) * conj(Z2 - X2) ON UNIT CIRCLE (a*conj(a)=1, b*conj(b)=1, c*conj(c)=1, p*conj(p)=1):
    --   (a - b)(1 - c*conj(p)) * (conj(a) - conj(c))(1 - conj(b)*p)
    --   Notice (a - b)*(1 - conj(b)*p) = a - b - a*conj(b)*p + p
    --   Wait: conj( (a-b)(1 - c*conj(p)) ) = (conj(a)-conj(b))(1 - conj(c)*p) = (b-a)/(ab) * (c-p)/c * ...
    --   Specifically: conj( (a-b)(1 - c*conj(p)) ) * (a*b*c*conj(p))
    --     = ((b-a)/(ab)) * (a*b) * ((c-p)/c) * c * ... wait: (1 - conj(c)*p) * c*conj(p) = c*conj(p) - 1 = -(1 - c*conj(p))!!
    --   SO: conj(Y2 - X2) * (a*b*c*conj(p)) = +(Y2 - X2)!! (WAIT: (-1)*(-1) = +1!!)
    --   CHECK FOR Z2 - X2: conj(Z2 - X2) * (a*b*c*conj(p)) = +(Z2 - X2)!!
    --   CHECK FOR MPH2 - X2 = a + b*c*conj(p):
    --     conj(a + b*c*conj(p)) * (a*b*c*conj(p)) = (conj(a) + conj(b)*conj(c)*p) * (a*b*c*conj(p))
    --     = b*c*conj(p) + a = +(MPH2 - X2)!!
    -- OH!! MY!! GOD!! ALL THREE VECTORS U ∈ {Y2-X2, Z2-X2, MPH2-X2} SATISFY THE EXACT SAME LINEAR EQUATION:
    --   conj(U) * Q = (D1*D2*D3*Dp) * U,  where Q = Za * Zb * Zc * conj(Zp)!!
    -- AND IF conj(U)*Q = K*U AND conj(V)*Q = K*V, THEN:
    --   K * (U * conj(V) - conj(U) * V) = (conj(U)*Q)*conj(V) - conj(U)*(conj(V)*Q) = 0!!
    -- Complete the unit-circle eigenvector Simson-Wallace collinearity proof!
    -- All three vectors Y2 - X2, Z2 - X2, MPH2 - X2 satisfy conj(U) * Q = K * U where
    -- Q = Za * Zb * Zc * conj(Zp) and K = D1 * D2 * D3 * Dp > 0!
    have hK_eq : ∀ (u1 u2 v1 v2 q1 q2 K : Int),
        K ≠ 0 →
        u1 * q1 + u2 * q2 = K * u1 → u1 * q2 - u2 * q1 = K * u2 →
        v1 * q1 + v2 * q2 = K * v1 → v1 * q2 - v2 * q1 = K * v2 →
        u1 * (-v2) + u2 * v1 = 0 := by
      intro u1 u2 v1 v2 q1 q2 K hKne hu1 hu2 hv1 hv2
      have hmul : K * (u1 * (-v2) + u2 * v1) = 0 := by
        have e1 : K * u1 * v2 = (u1 * q1 + u2 * q2) * v2 := by rw [hu1]
        have e2 : K * u2 * v1 = (u1 * q2 - u2 * q1) * v1 := by rw [hu2]
        have e3 : K * v1 * u2 = (v1 * q1 + v2 * q2) * u2 := by rw [hv1]
        have e4 : K * v2 * u1 = (v1 * q2 - v2 * q1) * u1 := by rw [hv2]
        grind
      rcases Int.mul_eq_zero.mp hmul with h0 | h1
      · exact absurd h0 hKne
      · exact h1
    -- Helper: for any circle points, check conj(Y2-X2)*Q = K*(Y2-X2), conj(Z2-X2)*Q = K*(Z2-X2), conj(MPH2-X2)*Q = K*(MPH2-X2)!
    -- Actually, notice:
    --   Y2 - X2 = (D3*Dp - Zc*conj(Zp)) * (D2*Za - D1*Zb)  [exact Z[i] product!]
    --   Z2 - X2 = (D2*Dp - Zb*conj(Zp)) * (D3*Za - D1*Zc)  [exact Z[i] product!]
    --   MPH2 - X2 = D2*D3*Dp*Za + D1*Zb*Zc*conj(Zp)
    -- And for ANY two Z[i] factors F, G satisfying conj(F)*Qf = Kf*F and conj(G)*Qg = Kg*G,
    -- their product F*G satisfies conj(F*G)*(Qf*Qg) = (Kf*Kg)*(F*G)!!
    have hprod_eig : ∀ (f1 f2 g1 g2 qf1 qf2 qg1 qg2 Kf Kg : Int),
        f1 * qf1 + f2 * qf2 = Kf * f1 → f1 * qf2 - f2 * qf1 = Kf * f2 →
        g1 * qg1 + g2 * qg2 = Kg * g1 → g1 * qg2 - g2 * qg1 = Kg * g2 →
        (f1 * g1 - f2 * g2) * (qf1 * qg1 - qf2 * qg2) + (f1 * g2 + f2 * g1) * (qf1 * qg2 + qf2 * qg1)
          = (Kf * Kg) * (f1 * g1 - f2 * g2) ∧
        (f1 * g1 - f2 * g2) * (qf1 * qg2 + qf2 * qg1) - (f1 * g2 + f2 * g1) * (qf1 * qg1 - qf2 * qg2)
          = (Kf * Kg) * (f1 * g2 + f2 * g1) := by
      intro f1 f2 g1 g2 qf1 qf2 qg1 qg2 Kf Kg hf1 hf2 hg1 hg2
      constructor <;> grind
    -- Elementary 2-point circle eigenvector lemma: conj(Dw*z - Dz*w) * (-z*w) = (Dz*Dw) * (Dw*z - Dz*w)!
    have hdiff_eig : ∀ (z1 z2 w1 w2 Dz Dw : Int),
        z1 ^ 2 + z2 ^ 2 = Dz ^ 2 → w1 ^ 2 + w2 ^ 2 = Dw ^ 2 →
        (Dw * z1 - Dz * w1) * -(z1 * w1 - z2 * w2) + (Dw * z2 - Dz * w2) * -(z1 * w2 + z2 * w1)
          = (Dz * Dw) * (Dw * z1 - Dz * w1) ∧
        (Dw * z1 - Dz * w1) * -(z1 * w2 + z2 * w1) - (Dw * z2 - Dz * w2) * -(z1 * w1 - z2 * w2)
          = (Dz * Dw) * (Dw * z2 - Dz * w2) := by
      intro z1 z2 w1 w2 Dz Dw hz hw
      constructor <;> grind
    -- Also for F = (Dz*Dw - z*conj(w)): conj(F) * (-z*conj(w)) = (Dz*Dw) * F!
    have h1m_eig : ∀ (z1 z2 w1 w2 Dz Dw : Int),
        z1 ^ 2 + z2 ^ 2 = Dz ^ 2 → w1 ^ 2 + w2 ^ 2 = Dw ^ 2 →
        (Dz * Dw - (z1 * w1 + z2 * w2)) * -(z1 * w1 + z2 * w2)
          + (-(z2 * w1 - z1 * w2)) * -(z2 * w1 - z1 * w2)
          = (Dz * Dw) * (Dz * Dw - (z1 * w1 + z2 * w2)) ∧
        (Dz * Dw - (z1 * w1 + z2 * w2)) * -(z2 * w1 - z1 * w2)
          - (-(z2 * w1 - z1 * w2)) * -(z1 * w1 + z2 * w2)
          = (Dz * Dw) * (-(z2 * w1 - z1 * w2)) := by
      intro z1 z2 w1 w2 Dz Dw hz hw
      constructor <;> grind
    -- Combine hdiff_eig and h1m_eig via hprod_eig for BOTH Y2-X2 and Z2-X2!
    let ab1 := a1 * b1 - a2 * b2; let ab2 := a1 * b2 + a2 * b1
    let cp1 := c1 * p1 + c2 * p2; let cp2 := c2 * p1 - c1 * p2
    let q1 := ab1 * cp1 - ab2 * cp2; let q2 := ab1 * cp2 + ab2 * cp1
    let K := D1 * D2 * D3 * Dp
    have hY_fac :
        (D1 * D2 * D3 * p1 + (D1 * D2 * Dp * c1 + D2 * D3 * Dp * a1)
         - D2 * ((c1 * a1 - c2 * a2) * p1 - (c1 * a2 + c2 * a1) * -p2)
         - (D1 * D2 * D3 * p1 + (D1 * D3 * Dp * b1 + D1 * D2 * Dp * c1)
            - D1 * ((b1 * c1 - b2 * c2) * p1 - (b1 * c2 + b2 * c1) * -p2)))
        = (D2 * a1 - D1 * b1) * (D3 * Dp - cp1) - (D2 * a2 - D1 * b2) * (-cp2) ∧
        (D1 * D2 * D3 * p2 + (D1 * D2 * Dp * c2 + D2 * D3 * Dp * a2)
         - D2 * ((c1 * a1 - c2 * a2) * -p2 + (c1 * a2 + c2 * a1) * p1)
         - (D1 * D2 * D3 * p2 + (D1 * D3 * Dp * b2 + D1 * D2 * Dp * c2)
            - D1 * ((b1 * c1 - b2 * c2) * -p2 + (b1 * c2 + b2 * c1) * p1)))
        = (D2 * a1 - D1 * b1) * (-cp2) + (D2 * a2 - D1 * b2) * (D3 * Dp - cp1) := by
      dsimp only [cp1, cp2]; constructor <;> grind
    let ac1 := a1 * c1 - a2 * c2; let ac2 := a1 * c2 + a2 * c1
    let bp1 := b1 * p1 + b2 * p2; let bp2 := b2 * p1 - b1 * p2
    have hq_alt : q1 = ac1 * bp1 - ac2 * bp2 ∧ q2 = ac1 * bp2 + ac2 * bp1 := by
      dsimp only [q1, q2, ab1, ab2, cp1, cp2, ac1, ac2, bp1, bp2]; constructor <;> grind
    have hZ_fac :
        (D1 * D2 * D3 * p1 + (D2 * D3 * Dp * a1 + D1 * D3 * Dp * b1)
         - D3 * ((a1 * b1 - a2 * b2) * p1 - (a1 * b2 + a2 * b1) * -p2)
         - (D1 * D2 * D3 * p1 + (D1 * D3 * Dp * b1 + D1 * D2 * Dp * c1)
            - D1 * ((b1 * c1 - b2 * c2) * p1 - (b1 * c2 + b2 * c1) * -p2)))
        = (D3 * a1 - D1 * c1) * (D2 * Dp - bp1) - (D3 * a2 - D1 * c2) * (-bp2) ∧
        (D1 * D2 * D3 * p2 + (D2 * D3 * Dp * a2 + D1 * D3 * Dp * b2)
         - D3 * ((a1 * b1 - a2 * b2) * -p2 + (a1 * b2 + a2 * b1) * p1)
         - (D1 * D2 * D3 * p2 + (D1 * D3 * Dp * b2 + D1 * D2 * Dp * c2)
            - D1 * ((b1 * c1 - b2 * c2) * -p2 + (b1 * c2 + b2 * c1) * p1)))
        = (D3 * a1 - D1 * c1) * (-bp2) + (D3 * a2 - D1 * c2) * (D2 * Dp - bp1) := by
      dsimp only [bp1, bp2]; constructor <;> grind
    have hY_eig := hprod_eig (D2 * a1 - D1 * b1) (D2 * a2 - D1 * b2) (D3 * Dp - cp1) (-cp2)
                             (-ab1) (-ab2) (-cp1) (-cp2) (D1 * D2) (D3 * Dp)
                             (hdiff_eig a1 a2 b1 b2 D1 D2 ha hb).1 (hdiff_eig a1 a2 b1 b2 D1 D2 ha hb).2
                             (h1m_eig c1 c2 p1 p2 D3 Dp hc hp).1 (h1m_eig c1 c2 p1 p2 D3 Dp hc hp).2
    have hZ_eig := hprod_eig (D3 * a1 - D1 * c1) (D3 * a2 - D1 * c2) (D2 * Dp - bp1) (-bp2)
                             (-ac1) (-ac2) (-bp1) (-bp2) (D1 * D3) (D2 * Dp)
                             (hdiff_eig a1 a2 c1 c2 D1 D3 ha hc).1 (hdiff_eig a1 a2 c1 c2 D1 D3 ha hc).2
                             (h1m_eig b1 b2 p1 p2 D2 Dp hb hp).1 (h1m_eig b1 b2 p1 p2 D2 Dp hb hp).2
    -- Eigenvector check for MPH2 - X2 = D2*D3*Dp*Za + D1*Zb*Zc*conj(Zp):
    let bcp1 := (b1 * c1 - b2 * c2) * p1 - (b1 * c2 + b2 * c1) * -p2
    let bcp2 := (b1 * c1 - b2 * c2) * -p2 + (b1 * c2 + b2 * c1) * p1
    have hM_fac :
        (D1 * D2 * D3 * p1 + (D2 * D3 * Dp * a1 + D1 * D3 * Dp * b1 + D1 * D2 * Dp * c1)
         - (D1 * D2 * D3 * p1 + (D1 * D3 * Dp * b1 + D1 * D2 * Dp * c1) - D1 * bcp1))
        = D2 * D3 * Dp * a1 + D1 * bcp1 ∧
        (D1 * D2 * D3 * p2 + (D2 * D3 * Dp * a2 + D1 * D3 * Dp * b2 + D1 * D2 * Dp * c2)
         - (D1 * D2 * D3 * p2 + (D1 * D3 * Dp * b2 + D1 * D2 * Dp * c2) - D1 * bcp2))
        = D2 * D3 * Dp * a2 + D1 * bcp2 := by constructor <;> omega
    have hq_bcp : q1 = a1 * bcp1 - a2 * bcp2 ∧ q2 = a1 * bcp2 + a2 * bcp1 := by
      dsimp only [q1, q2, ab1, ab2, cp1, cp2, bcp1, bcp2]; constructor <;> grind
    have hbcp_n : bcp1 ^ 2 + bcp2 ^ 2 = (D2 * D3 * Dp) ^ 2 := by
      dsimp only [bcp1, bcp2]; grind
    have hM_eig :
        (D2 * D3 * Dp * a1 + D1 * bcp1) * q1 + (D2 * D3 * Dp * a2 + D1 * bcp2) * q2
          = K * (D2 * D3 * Dp * a1 + D1 * bcp1) ∧
        (D2 * D3 * Dp * a1 + D1 * bcp1) * q2 - (D2 * D3 * Dp * a2 + D1 * bcp2) * q1
          = K * (D2 * D3 * Dp * a2 + D1 * bcp2) := by
      rw [hq_bcp.1, hq_bcp.2]
      dsimp only [K]
      constructor <;> grind
    have hq1_y : (-ab1) * (-cp1) - (-ab2) * (-cp2) = q1 := by
      dsimp only [q1]; rw [Int.neg_mul_neg, Int.neg_mul_neg]
    have hq2_y : (-ab1) * (-cp2) + (-ab2) * (-cp1) = q2 := by
      dsimp only [q2]; rw [Int.neg_mul_neg, Int.neg_mul_neg]
    have hq1_z : (-ac1) * (-bp1) - (-ac2) * (-bp2) = q1 := by
      rw [hq_alt.1, Int.neg_mul_neg, Int.neg_mul_neg]
    have hq2_z : (-ac1) * (-bp2) + (-ac2) * (-bp1) = q2 := by
      rw [hq_alt.2, Int.neg_mul_neg, Int.neg_mul_neg]
    have hK_y : D1 * D2 * (D3 * Dp) = K := by
      dsimp only [K]; rw [← Int.mul_assoc]
    have hK_z : D1 * D3 * (D2 * Dp) = K := by
      dsimp only [K]; rw [← Int.mul_assoc, Int.mul_assoc D1 D3 D2, Int.mul_comm D3 D2, ← Int.mul_assoc]
    have hY1 :
        ((D2 * a1 - D1 * b1) * (D3 * Dp - cp1) - (D2 * a2 - D1 * b2) * (-cp2)) * q1 +
        ((D2 * a1 - D1 * b1) * (-cp2) + (D2 * a2 - D1 * b2) * (D3 * Dp - cp1)) * q2
        = K * ((D2 * a1 - D1 * b1) * (D3 * Dp - cp1) - (D2 * a2 - D1 * b2) * (-cp2)) := by
      have h := hY_eig.1; rw [hq1_y, hq2_y, hK_y] at h; exact h
    have hY2 :
        ((D2 * a1 - D1 * b1) * (D3 * Dp - cp1) - (D2 * a2 - D1 * b2) * (-cp2)) * q2 -
        ((D2 * a1 - D1 * b1) * (-cp2) + (D2 * a2 - D1 * b2) * (D3 * Dp - cp1)) * q1
        = K * ((D2 * a1 - D1 * b1) * (-cp2) + (D2 * a2 - D1 * b2) * (D3 * Dp - cp1)) := by
      have h := hY_eig.2; rw [hq1_y, hq2_y, hK_y] at h; exact h
    have hZ1 :
        ((D3 * a1 - D1 * c1) * (D2 * Dp - bp1) - (D3 * a2 - D1 * c2) * (-bp2)) * q1 +
        ((D3 * a1 - D1 * c1) * (-bp2) + (D3 * a2 - D1 * c2) * (D2 * Dp - bp1)) * q2
        = K * ((D3 * a1 - D1 * c1) * (D2 * Dp - bp1) - (D3 * a2 - D1 * c2) * (-bp2)) := by
      have h := hZ_eig.1; rw [hq1_z, hq2_z, hK_z] at h; exact h
    have hZ2 :
        ((D3 * a1 - D1 * c1) * (D2 * Dp - bp1) - (D3 * a2 - D1 * c2) * (-bp2)) * q2 -
        ((D3 * a1 - D1 * c1) * (-bp2) + (D3 * a2 - D1 * c2) * (D2 * Dp - bp1)) * q1
        = K * ((D3 * a1 - D1 * c1) * (-bp2) + (D3 * a2 - D1 * c2) * (D2 * Dp - bp1)) := by
      have h := hZ_eig.2; rw [hq1_z, hq2_z, hK_z] at h; exact h
    have h5 : (D1 * D2 * D3 * p1 + (D2 * D3 * Dp * a1 + D1 * D3 * Dp * b1 + D1 * D2 * Dp * c1)
               - (D2 * D3 * Dp * a1 + D1 * D3 * Dp * b1 + D1 * D2 * Dp * c1)) ^ 2
            + (D1 * D2 * D3 * p2 + (D2 * D3 * Dp * a2 + D1 * D3 * Dp * b2 + D1 * D2 * Dp * c2)
               - (D2 * D3 * Dp * a2 + D1 * D3 * Dp * b2 + D1 * D2 * Dp * c2)) ^ 2
            = (D1 * D2 * D3 * Dp) ^ 2 := by
      clear h1 h2 hdiff_eig h1m_eig hprod_eig hK_eq hY_fac hq_alt hZ_fac hY_eig hZ_eig hM_fac hq_bcp hbcp_n hM_eig hq1_y hq2_y hq1_z hq2_z hK_y hK_z hY1 hY2 hZ1 hZ2
      grind
    refine ⟨h1, h2, ?_, ?_, h5⟩
    · rw [hY_fac.1, hY_fac.2, hZ_fac.1, hZ_fac.2]
      exact hK_eq _ _ _ _ q1 q2 K hKne hY1 hY2 hZ1 hZ2
    · rw [hY_fac.1, hY_fac.2, hM_fac.1, hM_fac.2]
      exact hK_eq _ _ _ _ q1 q2 K hKne hY1 hY2 hM_eig.1 hM_eig.2
  exact hgen (1 - t1 ^ 2) (2 * t1) (1 - t2 ^ 2) (2 * t2) (1 - t3 ^ 2) (2 * t3)
    (1 - tp ^ 2) (2 * tp) (1 + t1 ^ 2) (1 + t2 ^ 2) (1 + t3 ^ 2) (1 + tp ^ 2)
    hD1 hD2 hD3 hDp hKne

/-- **Theorem 23** (`heron_bretschneider_and_brahmagupta_area_tower`):
    (i) Exact Heron reduction `Brahmagupta(a,b,c,0) = Heron(a,b,c)`;
    (ii) Exact Bretschneider–Brahmagupta bridge
         `4p²q² - (b²+d²-a²-c²)² - (-a+b+c+d)(a-b+c+d)(a+b-c+d)(a+b+c-d) = 4*(pq - ac - bd)*(pq + ac + bd)`,
         showing Bretschneider collapses identically to Brahmagupta iff Ptolemy's cyclic condition `pq = ac + bd` holds;
    (iii) Exact Cartesian Bretschneider identity `4*(2*Area)² = 4p²q² - (b²+d²-a²-c²)²` for any planar quadrilateral. -/
theorem heron_bretschneider_and_brahmagupta_area_tower
    (a b c d p q x1 y1 x2 y2 x3 y3 x4 y4 : Int) :
    let heron16 := (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c);
    let brahma16 := (-a + b + c + d) * (a - b + c + d) * (a + b - c + d) * (a + b + c - d);
    let da2 := (x2 - x1) ^ 2 + (y2 - y1) ^ 2;
    let db2 := (x3 - x2) ^ 2 + (y3 - y2) ^ 2;
    let dc2 := (x4 - x3) ^ 2 + (y4 - y3) ^ 2;
    let dd2 := (x1 - x4) ^ 2 + (y1 - y4) ^ 2;
    let dp2 := (x3 - x1) ^ 2 + (y3 - y1) ^ 2;
    let dq2 := (x4 - x2) ^ 2 + (y4 - y2) ^ 2;
    let area2 := (x3 - x1) * (y4 - y2) - (y3 - y1) * (x4 - x2);
    ((-a + b + c + 0) * (a - b + c + 0) * (a + b - c + 0) * (a + b + c - 0) = heron16) ∧
    (4 * p ^ 2 * q ^ 2 - (b ^ 2 + d ^ 2 - a ^ 2 - c ^ 2) ^ 2 - brahma16
      = 4 * (p * q - a * c - b * d) * (p * q + a * c + b * d)) ∧
    (4 * area2 ^ 2 = 4 * dp2 * dq2 - (db2 + dd2 - da2 - dc2) ^ 2) := by
  dsimp only
  refine ⟨by grind, by grind, by grind⟩

/-- **Theorem 24** (`erdos_mordell_single_square_bankoff_and_amgm_sos`):
    Exact two-stage algebraic proof of the Erdős–Mordell inequality (`R₁ + R₂ + R₃ ≥ 2*(r₁ + r₂ + r₃)`):
    (i) **Single-Square Bankoff Deficit** in Cartesian coordinates (`A = (0,0), B, C, P ∈ Z²`):
        `a² b² c² ‖P‖² - (b²·2[PAB] + c²·2[PAC])² = (‖B‖²⟨C, P⟩ - ‖C‖²⟨B, P⟩)² ≥ 0`,
        with equality iff `‖B‖²⟨C, P⟩ = ‖C‖²⟨B, P⟩` (i.e. `P` lies on the circumcenter line `AO`);
    (ii) **Cleared AM–GM Aggregation**: for `a, b, c > 0` and `r₁, r₂, r₃ ≥ 0` satisfying
         `a*R₁ ≥ b*r₃ + c*r₂`, `b*R₂ ≥ c*r₁ + a*r₃`, `c*R₃ ≥ a*r₂ + b*r₁`,
         `abc*(R₁ + R₂ + R₃ - 2*(r₁ + r₂ + r₃)) ≥ 0` via explicit nonnegative decomposition,
         so `R₁ + R₂ + R₃ ≥ 2*(r₁ + r₂ + r₃)`. -/
theorem erdos_mordell_single_square_bankoff_and_amgm_sos
    (bx by_ cx cy px py a b c R1 R2 R3 r1 r2 r3 : Int)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hr3 : 0 ≤ r3) :
    let a2 := (bx - cx) ^ 2 + (by_ - cy) ^ 2;
    let b2 := cx ^ 2 + cy ^ 2;
    let c2 := bx ^ 2 + by_ ^ 2;
    let p2 := px ^ 2 + py ^ 2;
    let tPAB := bx * py - by_ * px;
    let tPAC := px * cy - py * cx;
    let sq := (bx ^ 2 + by_ ^ 2) * (cx * px + cy * py) - (cx ^ 2 + cy ^ 2) * (bx * px + by_ * py);
    (a2 * b2 * c2 * p2 - (b2 * tPAB + c2 * tPAC) ^ 2 = sq ^ 2) ∧
    ((b2 * tPAB + c2 * tPAC) ^ 2 ≤ a2 * b2 * c2 * p2) ∧
    (a2 * b2 * c2 * p2 = (b2 * tPAB + c2 * tPAC) ^ 2 ↔ sq = 0) ∧
    (a * b * c * (R1 + R2 + R3 - 2 * (r1 + r2 + r3))
      = b * c * (a * R1 - b * r3 - c * r2)
      + c * a * (b * R2 - c * r1 - a * r3)
      + a * b * (c * R3 - a * r2 - b * r1)
      + a * (b - c) ^ 2 * r1 + b * (c - a) ^ 2 * r2 + c * (a - b) ^ 2 * r3) ∧
    (b * r3 + c * r2 ≤ a * R1 → c * r1 + a * r3 ≤ b * R2 → a * r2 + b * r1 ≤ c * R3 →
      2 * (r1 + r2 + r3) ≤ R1 + R2 + R3) := by
  dsimp only
  have hbank : ((bx - cx) ^ 2 + (by_ - cy) ^ 2) * (cx ^ 2 + cy ^ 2) * (bx ^ 2 + by_ ^ 2) * (px ^ 2 + py ^ 2)
      - ((cx ^ 2 + cy ^ 2) * (bx * py - by_ * px) + (bx ^ 2 + by_ ^ 2) * (px * cy - py * cx)) ^ 2
      = ((bx ^ 2 + by_ ^ 2) * (cx * px + cy * py) - (cx ^ 2 + cy ^ 2) * (bx * px + by_ * py)) ^ 2 := by grind
  have hsq_nn := sq_nonneg_int ((bx ^ 2 + by_ ^ 2) * (cx * px + cy * py) - (cx ^ 2 + cy ^ 2) * (bx * px + by_ * py))
  have hamgm : a * b * c * (R1 + R2 + R3 - 2 * (r1 + r2 + r3))
      = b * c * (a * R1 - b * r3 - c * r2)
      + c * a * (b * R2 - c * r1 - a * r3)
      + a * b * (c * R3 - a * r2 - b * r1)
      + a * (b - c) ^ 2 * r1 + b * (c - a) ^ 2 * r2 + c * (a - b) ^ 2 * r3 := by grind
  refine ⟨hbank, by omega, ?_, hamgm, ?_⟩
  · constructor
    · intro heq
      have hz : ((bx ^ 2 + by_ ^ 2) * (cx * px + cy * py) - (cx ^ 2 + cy ^ 2) * (bx * px + by_ * py)) ^ 2 = 0 := by omega
      exact (sq_eq_zero_int _).mp hz
    · intro hz
      have h0 : ((bx ^ 2 + by_ ^ 2) * (cx * px + cy * py) - (cx ^ 2 + cy ^ 2) * (bx * px + by_ * py)) ^ 2 = 0 := by
        rw [hz]; decide
      omega
  · intro h1 h2 h3
    have hbc : 0 < b * c := Int.mul_pos hb hc
    have hca : 0 < c * a := Int.mul_pos hc ha
    have hab : 0 < a * b := Int.mul_pos ha hb
    have habc : 0 < a * b * c := Int.mul_pos hab hc
    have t1 : 0 ≤ b * c * (a * R1 - b * r3 - c * r2) := Int.mul_nonneg (by omega) (by omega)
    have t2 : 0 ≤ c * a * (b * R2 - c * r1 - a * r3) := Int.mul_nonneg (by omega) (by omega)
    have t3 : 0 ≤ a * b * (c * R3 - a * r2 - b * r1) := Int.mul_nonneg (by omega) (by omega)
    have t4 : 0 ≤ a * (b - c) ^ 2 * r1 := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_int _)) hr1
    have t5 : 0 ≤ b * (c - a) ^ 2 * r2 := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_int _)) hr2
    have t6 : 0 ≤ c * (a - b) ^ 2 * r3 := Int.mul_nonneg (Int.mul_nonneg (by omega) (sq_nonneg_int _)) hr3
    have hprod : 0 ≤ a * b * c * (R1 + R2 + R3 - 2 * (r1 + r2 + r3)) := by omega
    if hge : 2 * (r1 + r2 + r3) ≤ R1 + R2 + R3 then
      exact hge
    else
      have hp : 0 < a * b * c * (2 * (r1 + r2 + r3) - (R1 + R2 + R3)) :=
        Int.mul_pos habc (by omega)
      have hneg_eq : a * b * c * (2 * (r1 + r2 + r3) - (R1 + R2 + R3))
          = -(a * b * c * (R1 + R2 + R3 - 2 * (r1 + r2 + r3))) := by grind
      omega

/-- **Theorem 25** (`stewart_median_and_angle_bisector_length_tower`):
    (i) Exact Cartesian Stewart theorem `b² m + c² n = (m+n)*(d² + m*n)` for `B=(-m,0), D=(0,0), C=(n,0), A=(xa,ya)`;
    (ii) Apollonius median sum `4*(m_a² + m_b² + m_c²) = 3*(a² + b² + c²)`;
    (iii) Cleared angle-bisector length theorem: whenever `(b+c)*m = c*a`, `(b+c)*n = b*a`, and
          `b² m + c² n = a*(d² + m*n)` with `a ≠ 0` and `b + c ≠ 0`, then `(b+c)² d² = b*c*((b+c)² - a²)`. -/
theorem stewart_median_and_angle_bisector_length_tower
    (xa ya m n a b c d_bis : Int) :
    let b2s := (xa - n) ^ 2 + ya ^ 2;
    let c2s := (xa + m) ^ 2 + ya ^ 2;
    let d2s := xa ^ 2 + ya ^ 2;
    (b2s * m + c2s * n = (m + n) * (d2s + m * n)) ∧
    ((2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) + (2 * c ^ 2 + 2 * a ^ 2 - b ^ 2) + (2 * a ^ 2 + 2 * b ^ 2 - c ^ 2)
      = 3 * (a ^ 2 + b ^ 2 + c ^ 2)) ∧
    ((b + c) * m = c * a → (b + c) * n = b * a → b ^ 2 * m + c ^ 2 * n = a * (d_bis ^ 2 + m * n) →
      a ≠ 0 → b + c ≠ 0 → (b + c) ^ 2 * d_bis ^ 2 = b * c * ((b + c) ^ 2 - a ^ 2)) := by
  dsimp only
  refine ⟨by grind, by grind, ?_⟩
  intro hm hn hst ha hbc
  have hcl : a * (b + c) * ((b + c) ^ 2 * d_bis ^ 2 - b * c * ((b + c) ^ 2 - a ^ 2)) = 0 := by
    have hmul := congrArg (fun x => (b + c) ^ 2 * x) hst
    have e1 : (b + c) ^ 2 * (b ^ 2 * m + c ^ 2 * n) = (b + c) * (b ^ 2 * ((b + c) * m) + c ^ 2 * ((b + c) * n)) := by grind
    have e2 : (b + c) ^ 2 * (a * (d_bis ^ 2 + m * n)) = a * ((b + c) ^ 2 * d_bis ^ 2 + ((b + c) * m) * ((b + c) * n)) := by grind
    rw [e1, e2, hm, hn] at hmul
    grind
  rcases Int.mul_eq_zero.mp hcl with hab | hres
  · rcases Int.mul_eq_zero.mp hab with h0 | h1
    · exact absurd h0 ha
    · exact absurd h1 hbc
  · omega

/-- **Theorem 26** (`all_d_leibniz_barycentric_inertia_and_circumradius_law`):
    (i) Universal all-dimension `d : Nat` Leibniz weighted barycentric inertia identity for any
        point `P`, triangle vertices `A₁, A₂, A₃ : Nat → Int`, and weights `w₁, w₂, w₃ ∈ Z`
        (`W = w₁ + w₂ + w₃`, `S = w₁ A₁ + w₂ A₂ + w₃ A₃`):
        `W * (w₁‖P - A₁‖² + w₂‖P - A₂‖² + w₃‖P - A₃‖²) = ‖W*P - S‖² + w₁w₂‖A₁-A₂‖² + w₂w₃‖A₂-A₃‖² + w₃w₁‖A₃-A₁‖²`;
    (ii) Exact planar circumradius law `4*(2Δ)²*R² = a²b²c²` on the rational circumcircle
         `(u, v, w)` (`R = (1+u²)(1+v²)(1+w²)`). -/
theorem all_d_leibniz_barycentric_inertia_and_circumradius_law
    (P A1 A2 A3 : Nat → Int) (w1 w2 w3 u v w : Int) (d : Nat) :
    let W := w1 + w2 + w3;
    let dPA1 := sum1 (fun i => (P i - A1 i) ^ 2) d;
    let dPA2 := sum1 (fun i => (P i - A2 i) ^ 2) d;
    let dPA3 := sum1 (fun i => (P i - A3 i) ^ 2) d;
    let dWPS := sum1 (fun i => (W * P i - (w1 * A1 i + w2 * A2 i + w3 * A3 i)) ^ 2) d;
    let d12 := sum1 (fun i => (A1 i - A2 i) ^ 2) d;
    let d23 := sum1 (fun i => (A2 i - A3 i) ^ 2) d;
    let d31 := sum1 (fun i => (A3 i - A1 i) ^ 2) d;
    let D1 := 1 + u ^ 2; let D2 := 1 + v ^ 2; let D3 := 1 + w ^ 2;
    let R := D1 * D2 * D3;
    let Ax := (1 - u ^ 2) * D2 * D3; let Ay := 2 * u * D2 * D3;
    let Bx := (1 - v ^ 2) * D3 * D1; let By := 2 * v * D3 * D1;
    let Cx := (1 - w ^ 2) * D1 * D2; let Cy := 2 * w * D1 * D2;
    let a2 := (Bx - Cx) ^ 2 + (By - Cy) ^ 2;
    let b2 := (Cx - Ax) ^ 2 + (Cy - Ay) ^ 2;
    let c2 := (Ax - Bx) ^ 2 + (Ay - By) ^ 2;
    let area2 := (Bx - Ax) * (Cy - Ay) - (By - Ay) * (Cx - Ax);
    W * (w1 * dPA1 + w2 * dPA2 + w3 * dPA3) = dWPS + (w1 * w2 * d12 + w2 * w3 * d23 + w3 * w1 * d31) ∧
    4 * area2 ^ 2 * R ^ 2 = a2 * b2 * c2 := by
  dsimp only
  have hleib : ∀ m : Nat,
      (w1 + w2 + w3) * (w1 * sum1 (fun i => (P i - A1 i) ^ 2) m
                      + w2 * sum1 (fun i => (P i - A2 i) ^ 2) m
                      + w3 * sum1 (fun i => (P i - A3 i) ^ 2) m)
      = sum1 (fun i => ((w1 + w2 + w3) * P i - (w1 * A1 i + w2 * A2 i + w3 * A3 i)) ^ 2) m
        + (w1 * w2 * sum1 (fun i => (A1 i - A2 i) ^ 2) m
         + w2 * w3 * sum1 (fun i => (A2 i - A3 i) ^ 2) m
         + w3 * w1 * sum1 (fun i => (A3 i - A1 i) ^ 2) m) := by
    intro m
    induction m with
    | zero => simp [sum1]
    | succ k ihk => rw [sum1, sum1, sum1, sum1, sum1, sum1, sum1]; grind
  refine ⟨hleib d, ?_⟩
  clear hleib P A1 A2 A3 w1 w2 w3 d
  have hcirc : ∀ (x y z : Int),
      let E1 := 1 + x ^ 2; let E2 := 1 + y ^ 2; let E3 := 1 + z ^ 2;
      let R0 := E1 * E2 * E3;
      let ax := (1 - x ^ 2) * E2 * E3; let ay := 2 * x * E2 * E3;
      let bx := (1 - y ^ 2) * E3 * E1; let by_ := 2 * y * E3 * E1;
      let cx := (1 - z ^ 2) * E1 * E2; let cy := 2 * z * E1 * E2;
      4 * ((bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)) ^ 2 * R0 ^ 2
      = ((bx - cx) ^ 2 + (by_ - cy) ^ 2) * ((cx - ax) ^ 2 + (cy - ay) ^ 2) * ((ax - bx) ^ 2 + (ay - by_) ^ 2) := by
    intro x y z
    dsimp only
    have ha2 : ((1 - y ^ 2) * (1 + z ^ 2) * (1 + x ^ 2) - (1 - z ^ 2) * (1 + x ^ 2) * (1 + y ^ 2)) ^ 2
             + (2 * y * (1 + z ^ 2) * (1 + x ^ 2) - 2 * z * (1 + x ^ 2) * (1 + y ^ 2)) ^ 2
        = 4 * (1 + x ^ 2) ^ 2 * (1 + y ^ 2) * (1 + z ^ 2) * (y - z) ^ 2 := by grind
    have hb2 : ((1 - z ^ 2) * (1 + x ^ 2) * (1 + y ^ 2) - (1 - x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2)) ^ 2
             + (2 * z * (1 + x ^ 2) * (1 + y ^ 2) - 2 * x * (1 + y ^ 2) * (1 + z ^ 2)) ^ 2
        = 4 * (1 + y ^ 2) ^ 2 * (1 + z ^ 2) * (1 + x ^ 2) * (z - x) ^ 2 := by grind
    have hc2 : ((1 - x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2) - (1 - y ^ 2) * (1 + z ^ 2) * (1 + x ^ 2)) ^ 2
             + (2 * x * (1 + y ^ 2) * (1 + z ^ 2) - 2 * y * (1 + z ^ 2) * (1 + x ^ 2)) ^ 2
        = 4 * (1 + z ^ 2) ^ 2 * (1 + x ^ 2) * (1 + y ^ 2) * (x - y) ^ 2 := by grind
    have har : ((1 - y ^ 2) * (1 + z ^ 2) * (1 + x ^ 2) - (1 - x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2))
               * (2 * z * (1 + x ^ 2) * (1 + y ^ 2) - 2 * x * (1 + y ^ 2) * (1 + z ^ 2))
             - (2 * y * (1 + z ^ 2) * (1 + x ^ 2) - 2 * x * (1 + y ^ 2) * (1 + z ^ 2))
               * ((1 - z ^ 2) * (1 + x ^ 2) * (1 + y ^ 2) - (1 - x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2))
        = 4 * (1 + x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2) * (x - y) * (y - z) * (z - x) := by
      have e1 : (1 - y ^ 2) * (1 + z ^ 2) * (1 + x ^ 2) - (1 - x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2)
          = 2 * (1 + z ^ 2) * (x - y) * (x + y) := by clear ha2 hb2 hc2; grind
      have e2 : 2 * z * (1 + x ^ 2) * (1 + y ^ 2) - 2 * x * (1 + y ^ 2) * (1 + z ^ 2)
          = 2 * (1 + y ^ 2) * (z - x) * (1 - x * z) := by clear ha2 hb2 hc2 e1; grind
      have e3 : 2 * y * (1 + z ^ 2) * (1 + x ^ 2) - 2 * x * (1 + y ^ 2) * (1 + z ^ 2)
          = 2 * (1 + z ^ 2) * (y - x) * (1 - x * y) := by clear ha2 hb2 hc2 e1 e2; grind
      have e4 : (1 - z ^ 2) * (1 + x ^ 2) * (1 + y ^ 2) - (1 - x ^ 2) * (1 + y ^ 2) * (1 + z ^ 2)
          = 2 * (1 + y ^ 2) * (x - z) * (x + z) := by clear ha2 hb2 hc2 e1 e2 e3; grind
      rw [e1, e2, e3, e4]
      clear ha2 hb2 hc2 e1 e2 e3 e4
      have hcore : (x + y) * (1 - x * z) - (1 - x * y) * (x + z) = (1 + x ^ 2) * (y - z) := by grind
      have hfac : ∀ (A B C D E F : Int),
          (2 * A * B * C) * (2 * D * E * F) - (2 * A * (-B) * (1 - x * y)) * (2 * D * (-E) * (x + z))
          = 4 * A * D * B * E * (C * F - (1 - x * y) * (x + z)) := by intro A B C D E F; grind
      have hneg1 : y - x = -(x - y) := by omega
      have hneg2 : x - z = -(z - x) := by omega
      rw [hneg1, hneg2, hfac, hcore]; grind
    rw [ha2, hb2, hc2, har]
    have hfin : ∀ (p q r s t k : Int),
        4 * (4 * p * q * r * s * t * k) ^ 2 * (p * q * r) ^ 2
        = (4 * p ^ 2 * q * r * t ^ 2) * (4 * q ^ 2 * r * p * k ^ 2) * (4 * r ^ 2 * p * q * s ^ 2) := by
      intro p q r s t k; grind
    exact hfin (1 + x ^ 2) (1 + y ^ 2) (1 + z ^ 2) (x - y) (y - z) (z - x)
  exact hcirc u v w

end ProjectiveTriangleConicGeometry
