module
public import ProofAtlas.Nirenberg.Bridge

/-!
# A spectral criterion for prescribed Gauss curvature on the two-sphere

The statements agree with `Challenge.lean`, which contains every definition they use. The module
`Bridge` derives them from the theorems of the library.
-/

@[expose] public noncomputable section
namespace NirenbergProblem
open MeasureTheory Filter Topology Set
open scoped ContDiff
variable {n : ℕ}

/-! ### The definitions have the stated properties -/

/-- The harmonics are orthonormal for the normalized area. -/
theorem harmonics_orthonormal (i j : Harmonic) :
    (average fun s => harmonic i s * harmonic j s) = if i = j then 1 else 0 :=
  orthonormal i j

/-- Each harmonic of degree `ℓ` is an eigenfunction of the round Laplacian with eigenvalue
`-ℓ(ℓ+1)`. In a chart the round Laplacian is `((1 + x² + y²)²/4) (∂ₓ² + ∂ᵧ²)`. -/
theorem harmonics_eigenfunction (i : Harmonic) (c : Bool) (p : Plane) :
    (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 / 4 *
      (partialDeriv true (partialDeriv true (harmonic i ∘ chart c)) p +
        partialDeriv false (partialDeriv false (harmonic i ∘ chart c)) p) =
      -eigenvalue i * harmonic i (chart c p) :=
  eigenfunction i c p

/-- The test matrices are symmetric. -/
theorem testMatrix_symmetric (K : Sphere → ℝ) (n : ℕ) : (testMatrix K n).IsSymm :=
  symmetric K n

/-! ### The results -/

/-- **The spectral criterion.** For every smooth `K` the scores converge to a number `β`. A smooth
real function `u` for which `e^(2u) g₀` has Gauss curvature `K` exists if and only if `β > 0`. -/
theorem nirenberg_criterion {K : Sphere → ℝ} (hK : IsSmooth K) :
    ∃ β : ℝ, Tendsto (score K) atTop (𝓝 β) ∧ ((∃ u, HasCurvature K u) ↔ 0 < β) :=
  criterion hK

/-- **The least dilation.** Suppose the limit `β` of the scores is positive. Among all metrics
`e^(2u) g₀` with curvature `K`, the least possible value of `max e^u` is `1/β`, and some metric
attains it. -/
theorem least_dilation {K : Sphere → ℝ} (hK : IsSmooth K) {β : ℝ}
    (hβ : Tendsto (score K) atTop (𝓝 β)) (hpos : 0 < β) :
    IsLeast {D : ℝ | ∃ u, HasCurvature K u ∧ IsGreatest (range fun s => Real.exp (u s)) D} β⁻¹ :=
  dilation hK hβ hpos

/-- **Finite obstructions.** Let `b > 0` and let `B` be at least `1` and at least the `L²` norm of
`K`. Then `b ≤ β` holds exactly when every test with a rational `0 < t < b` and a level
`n ≥ 64 C(b, B, t)²` is passed. So if `β < b`, one failed test at a finite level proves it. -/
theorem finite_obstructions {K : Sphere → ℝ} (hK : IsSmooth K) {β : ℝ}
    (hβ : Tendsto (score K) atTop (𝓝 β)) {b B : ℝ} (hb : 0 < b) (hB : max 1 (l2Norm K) ≤ B) :
    b ≤ β ↔ ∀ t : ℚ, 0 < t → (t : ℝ) < b → ∀ n : ℕ, 64 * testConstant b B t ^ 2 ≤ n →
      (t : ℝ) - testError (testConstant b B t) n ≤ score K n :=
  obstructions hK hβ hb hB

/-- **The cost of interpolation.** Let `b > 0`. For every `L`, the coefficients of `K` through
degree `L` are those of the curvature of some metric with `e^(-u) ≥ b`. As `L` grows, the least
`L²` norm of such a curvature tends to the `L²` norm of `K` if `b ≤ β`, and lies between two
positive multiples of `L` for all large `L` if `β < b`. -/
theorem interpolation_cost {K : Sphere → ℝ} (hK : IsSmooth K) {β : ℝ}
    (hβ : Tendsto (score K) atTop (𝓝 β)) {b : ℝ} (hb : 0 < b) :
    (∀ L, (matchingNorms K b L).Nonempty) ∧
    (b ≤ β → Tendsto (fun L => sInf (matchingNorms K b L)) atTop (𝓝 (l2Norm K))) ∧
    (β < b → ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ L : ℕ in atTop,
      A * L ≤ sInf (matchingNorms K b L) ∧ sInf (matchingNorms K b L) ≤ D * L) :=
  cost hK hβ hb

end NirenbergProblem
