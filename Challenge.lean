module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A spectral criterion for prescribed Gauss curvature on the two-sphere

The Nirenberg problem asks which smooth functions `K` on the unit sphere are the Gauss curvature
of a metric `e^(2u) g₀`, where `g₀` is the round metric and `u` is a smooth real function. The
identification of the sphere is fixed, so no change of coordinates is allowed.

The criterion uses only the coefficients of `K` in spherical harmonics. For each level `n`,
`testMatrix K n` is a finite symmetric matrix whose entries are affine in the coefficients of
degree at most `4n`. The score `s n` is the positive part of its largest eigenvalue after an
explicit shift.

* `nirenberg_criterion`: the scores converge to a number `β`, and `K` is the curvature of such a
  metric exactly when `β > 0`.
* `least_dilation`: when `β > 0`, the least possible maximum of the length factor `e^u` over all
  metrics with curvature `K` is `1/β`, and it is attained.
* `finite_obstructions`: given a bound for the `L²` norm of `K`, the inequality `b ≤ β` is
  equivalent to an explicit countable list of inequalities for the scores.
* `interpolation_cost`: the harmonic coefficients of `K` through any degree `L` agree with those
  of the curvature of a metric with `e^u ≤ 1/b`. The infimum of the `L²` norms of such curvatures
  tends to the `L²` norm of `K` if `b ≤ β`, and grows linearly in `L` if `β < b`.
* `harmonics_orthonormal`, `harmonics_eigenfunction` and `testMatrix_symmetric` confirm that the
  definitions below have the properties used in this description.

No sign, symmetry or nondegeneracy is assumed for `K`. The criterion is a limit. It gives no
finite test that decides every smooth `K`, and the matrices are too large for practical use.
-/

@[expose] public noncomputable section
namespace NirenbergProblem
open MeasureTheory Filter Topology Set
open scoped ContDiff

/-! ### The sphere, metrics and Gauss curvature -/

/-- The coordinate plane. -/
abbrev Plane := ℝ × ℝ

/-- The unit sphere in three real coordinates. -/
abbrev Sphere := {p : ℝ × ℝ × ℝ // p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

/-- Inverse stereographic projection from the pole `(0, 0, 1)` for `c = true` and from
`(0, 0, -1)` for `c = false`. The two charts cover the sphere. -/
def chart (c : Bool) (p : Plane) : Sphere :=
  ⟨(2 * p.1 / (1 + p.1 ^ 2 + p.2 ^ 2), 2 * p.2 / (1 + p.1 ^ 2 + p.2 ^ 2),
    (if c then 1 else -1) * (1 - 2 / (1 + p.1 ^ 2 + p.2 ^ 2))), by
    have h : 1 + p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by positivity
    cases c <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> field_simp <;> ring⟩

/-- A real function on the sphere is smooth if it is smooth in both charts. -/
def IsSmooth (u : Sphere → ℝ) : Prop := ∀ c, ContDiff ℝ ∞ (u ∘ chart c)

/-- The partial derivative in the first coordinate (`a = true`) or the second (`a = false`). -/
def partialDeriv (a : Bool) (f : Plane → ℝ) (p : Plane) : ℝ :=
  deriv (fun t => f (if a then (p.1 + t, p.2) else (p.1, p.2 + t))) 0

/-- The Christoffel symbol `Γⁱⱼₖ` of the metric `g (dx² + dy²)`. -/
def christoffel (g : Plane → ℝ) (i j k : Bool) (p : Plane) : ℝ :=
  ((if i = j then partialDeriv k g p else 0) + (if i = k then partialDeriv j g p else 0) -
    (if j = k then partialDeriv i g p else 0)) / (2 * g p)

/-- The Gauss curvature of the metric `g (dx² + dy²)`: the first component of `R(∂₁, ∂₂)∂₂`
divided by `g`, with `R` computed from the Christoffel symbols. -/
def gaussCurvature (g : Plane → ℝ) (p : Plane) : ℝ :=
  let Γ := christoffel g
  (partialDeriv true (Γ true false false) p - partialDeriv false (Γ true true false) p +
    (Γ true true true p * Γ true false false p + Γ true true false p * Γ false false false p) -
    (Γ true false true p * Γ true true false p + Γ true false false p * Γ false true false p)) /
    g p

/-- The coefficient of the metric `e^(2u) g₀` in a chart. The round metric `g₀` has the
coefficient `4/(1 + x² + y²)²`. -/
def metricCoefficient (u : Sphere → ℝ) (c : Bool) (p : Plane) : ℝ :=
  Real.exp (2 * u (chart c p)) * 4 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2

/-- The function `u` is smooth and the metric `e^(2u) g₀` has Gauss curvature `K`. -/
def HasCurvature (K u : Sphere → ℝ) : Prop :=
  IsSmooth u ∧ ∀ c p, gaussCurvature (metricCoefficient u c) p = K (chart c p)

/-! ### Spherical harmonics -/

/-- The mean of a function over the sphere, computed in one chart with the area density of the
round metric. -/
def average (f : Sphere → ℝ) : ℝ :=
  (∫ p, f (chart true p) * (4 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2)) /
    ∫ p : Plane, 4 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2

/-- The `L²` norm with respect to the normalized area. -/
def l2Norm (f : Sphere → ℝ) : ℝ := Real.sqrt (average fun s => f s * f s)

/-- The index `⟨ℓ, a⟩` of a real spherical harmonic of degree `ℓ`. The values `a = 0, …, ℓ` stand
for the cosine type of order `a`, and `a = ℓ+1, …, 2ℓ` for the sine type of order `a - ℓ`. -/
abbrev Harmonic := Σ l : ℕ, Fin (2 * l + 1)

/-- The factor in `z` of the harmonics of order `m` and degree `m + j`: the associated Legendre
polynomial without its power of `1 - z²`, scaled to have leading coefficient one. -/
def legendre (m : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, z => z
  | j + 2, z => z * legendre m (j + 1) z -
      (j + 1) * (2 * m + j + 1) / ((2 * m + 2 * j + 1) * (2 * m + 2 * j + 3)) * legendre m j z

/-- The real spherical harmonic before normalization: the Legendre factor times the real or
imaginary part of `(x + iy)^m`, where `m` is the order. -/
def rawHarmonic (i : Harmonic) (s : Sphere) : ℝ :=
  let w : ℂ := ⟨s.1.1, s.1.2.1⟩
  let a := i.2.val
  if a ≤ i.1 then legendre a (i.1 - a) s.1.2.2 * (w ^ a).re
  else legendre (a - i.1) (i.1 - (a - i.1)) s.1.2.2 * (w ^ (a - i.1)).im

/-- The spherical harmonic `Yᵢ`, normalized in `L²`. -/
def harmonic (i : Harmonic) (s : Sphere) : ℝ :=
  (Real.sqrt (average fun s => rawHarmonic i s * rawHarmonic i s))⁻¹ * rawHarmonic i s

/-- The coefficient of `f` with respect to `Yᵢ`. -/
def coefficient (f : Sphere → ℝ) (i : Harmonic) : ℝ := average fun s => harmonic i s * f s

/-- The mean of the product of three harmonics. -/
def triple (i p q : Harmonic) : ℝ := average fun s => harmonic i s * (harmonic p s * harmonic q s)

/-- The eigenvalue `ℓ(ℓ+1)` of minus the Laplacian on harmonics of degree `ℓ`. -/
def eigenvalue (i : Harmonic) : ℝ := (i.1 : ℝ) * (i.1 + 1)

/-! ### The test matrices -/

/-- The indices of the harmonics of degree at most `n`. -/
abbrev Index (n : ℕ) := Σ l : Fin (n + 1), Fin (2 * l.val + 1)

/-- The harmonic with a given index. -/
abbrev Index.up {n : ℕ} (i : Index n) : Harmonic := ⟨i.1.val, i.2⟩

/-- Exponents of monomials in one variable for each harmonic of degree at most `n` and one more
variable, denoted `none`. Exponents through `n³ + 8` leave room for the products below. -/
abbrev Exponents (n : ℕ) := Option (Index n) → Fin (n ^ 3 + 9)

/-- The Jacobi matrix of the normalized Hermite polynomials: it sends the basis vector `e_k` to
`√(k+1) e_(k+1) + √k e_(k-1)`. -/
def jacobi (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun x y =>
    (if x.val = y.val + 1 then Real.sqrt x.val else 0) +
    (if y.val = x.val + 1 then Real.sqrt y.val else 0)

variable {n : ℕ}

/-- The Jacobi matrix acting in the variable `j`. -/
def variableMatrix (j : Option (Index n)) : Matrix (Exponents n) (Exponents n) ℝ :=
  Matrix.of fun x y =>
    ∏ k, (if j = k then jacobi (n ^ 3 + 9) else 1 : Matrix _ _ ℝ) (x k) (y k)

/-- The matrix `A = X_none / n`. -/
def scalarMatrix (n : ℕ) : Matrix (Exponents n) (Exponents n) ℝ :=
  (n : ℝ)⁻¹ • variableMatrix none

/-- The matrix `Cᵢ = Xᵢ / (n (1 + λᵢ))` for a harmonic of degree at most `n`. -/
def modeMatrix (i : Index n) : Matrix (Exponents n) (Exponents n) ℝ :=
  ((n : ℝ) * (1 + eigenvalue i.up))⁻¹ • variableMatrix (some i)

/-- The coefficients `Uᵢ` of `A² + (∑ₚ Cₚ Yₚ)²` in the harmonics of degree at most `2n`. -/
def squareMatrix (i : Index (2 * n)) : Matrix (Exponents n) (Exponents n) ℝ :=
  (if i = ⟨0, 0⟩ then scalarMatrix n ^ 2 else 0) +
    ∑ p : Index n, ∑ q : Index n, triple i.up p.up q.up • (modeMatrix p * modeMatrix q)

/-- The coefficients `Tᵢ` of `v² + v Δv - |∇v|²` for `v = ∑ₚ Uₚ Yₚ`. This is the curvature
expression of the metric `v⁻² g₀`. -/
def curvatureMatrix (i : Index (4 * n)) : Matrix (Exponents n) (Exponents n) ℝ :=
  ∑ p : Index (2 * n), ∑ q : Index (2 * n),
    ((1 + eigenvalue i.up / 2 - eigenvalue p.up - eigenvalue q.up) * triple i.up p.up q.up) •
      (squareMatrix p * squareMatrix q)

/-- The matrix `A² + n ∑ᵢ (2 Kᵢ Tᵢ - Tᵢ²)/(1 + λᵢ)`, restricted after all multiplications to
the monomials of total degree at most `n³`. -/
def testMatrix (K : Sphere → ℝ) (n : ℕ) :
    Matrix {x : Exponents n // ∑ j, (x j).val ≤ n ^ 3}
      {x : Exponents n // ∑ j, (x j).val ≤ n ^ 3} ℝ :=
  (scalarMatrix n ^ 2 + (n : ℝ) • ∑ i : Index (4 * n), (1 + eigenvalue i.up)⁻¹ •
    ((2 * coefficient K i.up) • curvatureMatrix i - curvatureMatrix i ^ 2)).submatrix
      Subtype.val Subtype.val

/-- The score `s n`: the positive part of the largest eigenvalue of the test matrix minus
`n ∑ᵢ Kᵢ²/(1 + λᵢ)`. The matrix is symmetric, so its spectrum is a finite set of reals. -/
def score (K : Sphere → ℝ) (n : ℕ) : ℝ :=
  max 0 (sSup (spectrum ℝ (testMatrix K n)) -
    n * ∑ i : Index (4 * n), coefficient K i.up ^ 2 / (1 + eigenvalue i.up))

/-! ### Quantities in the quantitative results -/

/-- The constant `C(b, B, t)` in `finite_obstructions`. Here `B` bounds the `L²` norm of the
curvature and `t < b`. -/
def testConstant (b B t : ℝ) : ℝ :=
  200 * (1 + B + b + B * 4 ^ ⌈2 * (B / b ^ 2)⌉₊ + B / b ^ 2 + (b - t)⁻¹) ^ 6

/-- The error term `10²¹ C⁸ (1 + ∑_{j<n} 1/(j+1)) / n` of the test at level `n`. -/
def testError (C : ℝ) (n : ℕ) : ℝ :=
  10 ^ 21 * C ^ 8 * (1 + ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹) / n

/-- The `L²` norms of the curvatures `F` of metrics `e^(2u) g₀` with `e^(-u) ≥ b` whose harmonic
coefficients of degree at most `L` agree with those of `K`. -/
def matchingNorms (K : Sphere → ℝ) (b : ℝ) (L : ℕ) : Set ℝ :=
  {r | ∃ F u, HasCurvature F u ∧ (∀ s, b ≤ Real.exp (-u s)) ∧
    (∀ i : Harmonic, i.1 ≤ L → coefficient F i = coefficient K i) ∧ l2Norm F = r}

/-! ### The definitions have the stated properties -/

/-- The harmonics are orthonormal for the normalized area. -/
theorem harmonics_orthonormal (i j : Harmonic) :
    (average fun s => harmonic i s * harmonic j s) = if i = j then 1 else 0 :=
  sorry

/-- Each harmonic of degree `ℓ` is an eigenfunction of the round Laplacian with eigenvalue
`-ℓ(ℓ+1)`. In a chart the round Laplacian is `((1 + x² + y²)²/4) (∂ₓ² + ∂ᵧ²)`. -/
theorem harmonics_eigenfunction (i : Harmonic) (c : Bool) (p : Plane) :
    (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 / 4 *
      (partialDeriv true (partialDeriv true (harmonic i ∘ chart c)) p +
        partialDeriv false (partialDeriv false (harmonic i ∘ chart c)) p) =
      -eigenvalue i * harmonic i (chart c p) :=
  sorry

/-- The test matrices are symmetric. -/
theorem testMatrix_symmetric (K : Sphere → ℝ) (n : ℕ) : (testMatrix K n).IsSymm :=
  sorry

/-! ### The results -/

/-- **The spectral criterion.** For every smooth `K` the scores converge to a number `β`. A smooth
real function `u` for which `e^(2u) g₀` has Gauss curvature `K` exists if and only if `β > 0`. -/
theorem nirenberg_criterion {K : Sphere → ℝ} (hK : IsSmooth K) :
    ∃ β : ℝ, Tendsto (score K) atTop (𝓝 β) ∧ ((∃ u, HasCurvature K u) ↔ 0 < β) :=
  sorry

/-- **The least dilation.** Suppose the limit `β` of the scores is positive. Among all metrics
`e^(2u) g₀` with curvature `K`, the least possible value of `max e^u` is `1/β`, and some metric
attains it. -/
theorem least_dilation {K : Sphere → ℝ} (hK : IsSmooth K) {β : ℝ}
    (hβ : Tendsto (score K) atTop (𝓝 β)) (hpos : 0 < β) :
    IsLeast {D : ℝ | ∃ u, HasCurvature K u ∧ IsGreatest (range fun s => Real.exp (u s)) D} β⁻¹ :=
  sorry

/-- **Finite obstructions.** Let `b > 0` and let `B` be at least `1` and at least the `L²` norm of
`K`. Then `b ≤ β` holds exactly when every test with a rational `0 < t < b` and a level
`n ≥ 64 C(b, B, t)²` is passed. So if `β < b`, one failed test at a finite level proves it. -/
theorem finite_obstructions {K : Sphere → ℝ} (hK : IsSmooth K) {β : ℝ}
    (hβ : Tendsto (score K) atTop (𝓝 β)) {b B : ℝ} (hb : 0 < b) (hB : max 1 (l2Norm K) ≤ B) :
    b ≤ β ↔ ∀ t : ℚ, 0 < t → (t : ℝ) < b → ∀ n : ℕ, 64 * testConstant b B t ^ 2 ≤ n →
      (t : ℝ) - testError (testConstant b B t) n ≤ score K n :=
  sorry

/-- **The cost of interpolation.** Let `b > 0`. For every `L`, the coefficients of `K` through
degree `L` are those of the curvature of some metric with `e^(-u) ≥ b`. As `L` grows, the infimum
of the `L²` norms of such curvatures tends to the `L²` norm of `K` if `b ≤ β`, and lies between
two positive multiples of `L` for all large `L` if `β < b`. -/
theorem interpolation_cost {K : Sphere → ℝ} (hK : IsSmooth K) {β : ℝ}
    (hβ : Tendsto (score K) atTop (𝓝 β)) {b : ℝ} (hb : 0 < b) :
    (∀ L, (matchingNorms K b L).Nonempty) ∧
    (b ≤ β → Tendsto (fun L => sInf (matchingNorms K b L)) atTop (𝓝 (l2Norm K))) ∧
    (β < b → ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ L : ℕ in atTop,
      A * L ≤ sInf (matchingNorms K b L) ∧ sInf (matchingNorms K b L) ≤ D * L) :=
  sorry

end NirenbergProblem
