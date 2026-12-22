module

public import ProofAtlas.Nirenberg.Statement
public import ProofAtlas.Nirenberg.Dilation
public import ProofAtlas.Nirenberg.Exact
public import ProofAtlas.Nirenberg.Obstructions
public import ProofAtlas.Nirenberg.Orthonormal

/-!
# From the library to the statements of `Challenge.lean`

The statements in `Challenge.lean` use only the definitions of `Statement`. Here we prove that
these definitions agree with the ones in the other modules and derive the seven theorems. The
steps that are not mere unfolding are the Legendre recurrence, the powers of `x + iy`, and the
description of the largest eigenvalue as the supremum of the spectrum.
-/

public noncomputable section

namespace NirenbergProblem

open MeasureTheory Filter Topology Set
open scoped ContDiff
open ProofAtlas.Nirenberg (Smooth Realizes Solves beta minimum reciprocal)
open ProofAtlas.Nirenberg.Spectral.Series (spectralScore table)

/-! ### Metrics -/

theorem isSmooth_iff (u : Sphere → ℝ) : IsSmooth u ↔ Smooth u :=
  (ProofAtlas.Nirenberg.smooth_iff_contDiff u).symm

theorem hasCurvature_iff (K u : Sphere → ℝ) : HasCurvature K u ↔ Realizes K u :=
  and_congr (isSmooth_iff u) Iff.rfl

/-! ### Harmonics -/

theorem sector_eq (m : ℕ) (s : Sphere) :
    (ProofAtlas.Nirenberg.Harmonic.sector m).1 s = ((⟨s.1.1, s.1.2.1⟩ : ℂ) ^ m).re ∧
      (ProofAtlas.Nirenberg.Harmonic.sector m).2 s = ((⟨s.1.1, s.1.2.1⟩ : ℂ) ^ m).im := by
  induction m with
  | zero => simp [ProofAtlas.Nirenberg.Harmonic.sector]
  | succ m ih =>
    simp only [ProofAtlas.Nirenberg.Harmonic.sector, ProofAtlas.Nirenberg.Harmonic.x,
      ProofAtlas.Nirenberg.Harmonic.y, pow_succ, Complex.mul_re, Complex.mul_im, ih.1, ih.2]
    constructor <;> ring

/-- Closed form of the auxiliary sequence in the recurrence of the library. -/
theorem tower_d (m j : ℕ) (b : Bool) :
    (ProofAtlas.Nirenberg.Harmonic.tower m b (j + 1)).d =
      ((j : ℝ) + 1) * (2 * m + j + 1) / (2 * m + 2 * j + 1) := by
  induction j with
  | zero =>
    have h : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    simp [ProofAtlas.Nirenberg.Harmonic.tower, ProofAtlas.Nirenberg.Harmonic.Level.up,
      ProofAtlas.Nirenberg.Harmonic.nextD, div_self h]
  | succ j ih =>
    have h₁ : (2 * (m : ℝ) + 2 * j + 1) ≠ 0 := by positivity
    have h₂ : (2 * (m : ℝ) + 2 * j + 3) ≠ 0 := by positivity
    have h₃ : (2 * ((m : ℝ) + (j + 1)) + 1) ≠ 0 := by positivity
    have h₄ : (2 * (m : ℝ) + 2 * (j + 1) + 1) ≠ 0 := by positivity
    rw [ProofAtlas.Nirenberg.Harmonic.tower, ProofAtlas.Nirenberg.Harmonic.Level.up,
      ProofAtlas.Nirenberg.Harmonic.nextD, ih]
    push_cast
    field_simp
    ring

theorem tower_eq (m : ℕ) (b : Bool) (s : Sphere) : ∀ j : ℕ,
    (ProofAtlas.Nirenberg.Harmonic.tower m b j).F s = legendre m j s.1.2.2 *
      (if b then ((⟨s.1.1, s.1.2.1⟩ : ℂ) ^ m).re else ((⟨s.1.1, s.1.2.1⟩ : ℂ) ^ m).im)
  | 0 => by
    cases b <;> simp [ProofAtlas.Nirenberg.Harmonic.tower, legendre, sector_eq]
  | 1 => by
    have h := tower_eq m b s 0
    simp only [legendre, one_mul] at h
    rw [ProofAtlas.Nirenberg.Harmonic.tower, ProofAtlas.Nirenberg.Harmonic.Level.up]
    dsimp only
    rw [h, legendre]
    simp [ProofAtlas.Nirenberg.Harmonic.tower, ProofAtlas.Nirenberg.Harmonic.z]
  | j + 2 => by
    have h₀ := tower_eq m b s j
    have h₁ := tower_eq m b s (j + 1)
    have hW : (ProofAtlas.Nirenberg.Harmonic.tower m b (j + 1)).W s =
        (ProofAtlas.Nirenberg.Harmonic.tower m b (j + 1)).d *
          (ProofAtlas.Nirenberg.Harmonic.tower m b j).F s := rfl
    have hF : (ProofAtlas.Nirenberg.Harmonic.tower m b (j + 2)).F s =
        s.1.2.2 * (ProofAtlas.Nirenberg.Harmonic.tower m b (j + 1)).F s -
          (2 * ((m : ℝ) + (j + 1 : ℕ)) + 1)⁻¹ *
            (ProofAtlas.Nirenberg.Harmonic.tower m b (j + 1)).W s := rfl
    have e₁ : (2 * (m : ℝ) + 2 * j + 1) ≠ 0 := by positivity
    have e₂ : (2 * (m : ℝ) + 2 * j + 3) ≠ 0 := by positivity
    have e₃ : (2 * ((m : ℝ) + (j + 1 : ℕ)) + 1) = 2 * (m : ℝ) + 2 * j + 3 := by push_cast; ring
    rw [hF, hW, tower_d, h₀, h₁, e₃, legendre]
    field_simp

theorem rawHarmonic_eq : rawHarmonic = ProofAtlas.Nirenberg.Harmonic.Y := by
  funext i s
  unfold rawHarmonic ProofAtlas.Nirenberg.Harmonic.Y
  dsimp only
  split_ifs <;> simp [tower_eq]

theorem harmonic_eq : harmonic = ProofAtlas.Nirenberg.Harmonic.Yhat := by
  unfold harmonic
  rw [rawHarmonic_eq]
  rfl

theorem coefficient_eq : coefficient = ProofAtlas.Nirenberg.Harmonic.coefficient := by
  unfold coefficient
  rw [harmonic_eq]
  rfl

theorem triple_eq : triple = ProofAtlas.Nirenberg.Harmonic.gaunt := by
  unfold triple
  rw [harmonic_eq]
  rfl

/-! ### Matrices -/

variable {n : ℕ}

theorem squareMatrix_eq (K : Sphere → ℝ) (i : Index (2 * n)) :
    squareMatrix i = (table ProofAtlas.Nirenberg.Harmonic.gaunt
      (ProofAtlas.Nirenberg.Harmonic.coefficient K) n).V n
        (ProofAtlas.Nirenberg.Spectral.act (ProofAtlas.Nirenberg.Spectral.jacobi (n ^ 3 + 9)))
        i := by
  unfold squareMatrix
  rw [triple_eq]
  rfl

theorem curvatureMatrix_eq (K : Sphere → ℝ) (i : Index (4 * n)) :
    curvatureMatrix i = (table ProofAtlas.Nirenberg.Harmonic.gaunt
      (ProofAtlas.Nirenberg.Harmonic.coefficient K) n).R n
        (ProofAtlas.Nirenberg.Spectral.act (ProofAtlas.Nirenberg.Spectral.jacobi (n ^ 3 + 9)))
        i := by
  unfold curvatureMatrix
  rw [triple_eq]
  simp only [squareMatrix_eq K]
  rfl

theorem testMatrix_eq (K : Sphere → ℝ) (n : ℕ) :
    testMatrix K n = (table ProofAtlas.Nirenberg.Harmonic.gaunt
      (ProofAtlas.Nirenberg.Harmonic.coefficient K) n).testMatrix n := by
  unfold testMatrix
  rw [coefficient_eq]
  simp only [curvatureMatrix_eq K]
  rfl

/-- The largest eigenvalue is the supremum of the real spectrum. -/
theorem largest_eq {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B] {A : Matrix B B ℝ}
    (hA : A.IsHermitian) : sSup (spectrum ℝ A) = ProofAtlas.Nirenberg.Spectral.largest hA := by
  rw [hA.spectrum_real_eq_range_eigenvalues, ProofAtlas.Nirenberg.Spectral.largest,
    Finset.sup'_univ_eq_ciSup]
  rfl

theorem score_eq (K : Sphere → ℝ) (n : ℕ) : score K n = spectralScore K n := by
  have h := largest_eq ((table ProofAtlas.Nirenberg.Harmonic.gaunt
    (ProofAtlas.Nirenberg.Harmonic.coefficient K) n).testMatrix_hermitian n)
  rw [score, testMatrix_eq, coefficient_eq, h]
  rfl

theorem limit_eq {K : Sphere → ℝ} (hK : IsSmooth K) {β : ℝ}
    (hβ : Tendsto (score K) atTop (𝓝 β)) : β = beta K := by
  rw [funext (score_eq K)] at hβ
  exact tendsto_nhds_unique hβ
    (ProofAtlas.Nirenberg.Spectral.Series.score_tendsto ((isSmooth_iff K).mp hK))

/-! ### The cost of interpolation -/

theorem matchingNorms_eq (K : Sphere → ℝ) (b : ℝ) (L : ℕ) :
    matchingNorms K b L = ProofAtlas.Nirenberg.Interpolation.costs K b L := by
  have hm (i : Harmonic) : i ∈ ProofAtlas.Nirenberg.Harmonic.modes L ↔ i.1 ≤ L := by
    simp [ProofAtlas.Nirenberg.Harmonic.modes]
  unfold matchingNorms
  rw [coefficient_eq]
  ext r
  constructor
  · rintro ⟨F, u, hu, hb, hc, rfl⟩
    exact ⟨F, reciprocal u, ⟨((hasCurvature_iff F u).mp hu).solves, hb,
      fun i hi => hc i ((hm i).mp hi)⟩, rfl⟩
  · rintro ⟨F, v, ⟨hv, hb, hc⟩, rfl⟩
    refine ⟨F, fun s => -Real.log (v s), (hasCurvature_iff F _).mpr hv.realizes, fun s => ?_,
      fun i hi => hc i ((hm i).mpr hi), rfl⟩
    rw [neg_neg, Real.exp_log (hv.2.1 s)]
    exact hb s

/-! ### The seven theorems -/

theorem orthonormal (i j : Harmonic) :
    (average fun s => harmonic i s * harmonic j s) = if i = j then 1 else 0 := by
  rw [harmonic_eq]
  exact ProofAtlas.Nirenberg.Harmonic.pairing_Yhat i j

theorem eigenfunction (i : Harmonic) (c : Bool) (p : Plane) :
    (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 / 4 *
      (partialDeriv true (partialDeriv true (harmonic i ∘ chart c)) p +
        partialDeriv false (partialDeriv false (harmonic i ∘ chart c)) p) =
      -eigenvalue i * harmonic i (chart c p) := by
  rw [harmonic_eq]
  exact ProofAtlas.Nirenberg.Harmonic.lap_Yhat i c p

theorem symmetric (K : Sphere → ℝ) (n : ℕ) : (testMatrix K n).IsSymm := by
  have h := (table ProofAtlas.Nirenberg.Harmonic.gaunt
    (ProofAtlas.Nirenberg.Harmonic.coefficient K) n).testMatrix_hermitian n
  rw [← testMatrix_eq] at h
  simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem criterion {K : Sphere → ℝ} (hK : IsSmooth K) :
    ∃ β : ℝ, Tendsto (score K) atTop (𝓝 β) ∧ ((∃ u, HasCurvature K u) ↔ 0 < β) := by
  have h := ProofAtlas.Nirenberg.Spectral.Series.spectral_characterization
    ((isSmooth_iff K).mp hK)
  refine ⟨beta K, ?_, ?_⟩
  · rw [funext (score_eq K)]
    exact h.1
  · simp only [hasCurvature_iff]
    exact h.2.1

theorem dilation {K : Sphere → ℝ} (hK : IsSmooth K) {β : ℝ}
    (hβ : Tendsto (score K) atTop (𝓝 β)) (hpos : 0 < β) :
    IsLeast {D : ℝ | ∃ u, HasCurvature K u ∧ IsGreatest (range fun s => Real.exp (u s)) D}
      β⁻¹ := by
  obtain rfl := limit_eq hK hβ
  simp only [hasCurvature_iff]
  exact ProofAtlas.Nirenberg.least_dilation hK hpos

theorem obstructions {K : Sphere → ℝ} (hK : IsSmooth K) {β : ℝ}
    (hβ : Tendsto (score K) atTop (𝓝 β)) {b B : ℝ} (hb : 0 < b) (hB : max 1 (l2Norm K) ≤ B) :
    b ≤ β ↔ ∀ t : ℚ, 0 < t → (t : ℝ) < b → ∀ n : ℕ, 64 * testConstant b B t ^ 2 ≤ n →
      (t : ℝ) - testError (testConstant b B t) n ≤ score K n := by
  obtain rfl := limit_eq hK hβ
  simp only [score_eq]
  exact ProofAtlas.Nirenberg.finite_obstructions ((isSmooth_iff K).mp hK) hb hB

theorem cost {K : Sphere → ℝ} (hK : IsSmooth K) {β : ℝ}
    (hβ : Tendsto (score K) atTop (𝓝 β)) {b : ℝ} (hb : 0 < b) :
    (∀ L, (matchingNorms K b L).Nonempty) ∧
    (b ≤ β → Tendsto (fun L => sInf (matchingNorms K b L)) atTop (𝓝 (l2Norm K))) ∧
    (β < b → ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ L : ℕ in atTop,
      A * L ≤ sInf (matchingNorms K b L) ∧ sInf (matchingNorms K b L) ≤ D * L) := by
  obtain rfl := limit_eq hK hβ
  simp only [matchingNorms_eq]
  exact ProofAtlas.Nirenberg.Interpolation.interpolation_cost ((isSmooth_iff K).mp hK) hb

end NirenbergProblem
