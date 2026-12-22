import ProofAtlas.Nirenberg.FirstMatrix
import ProofAtlas.Nirenberg.Dilation
import ProofAtlas.Nirenberg.RoundCheck
import ProofAtlas.Nirenberg.FirstLevel
import ProofAtlas.Nirenberg.HeightCheck
import ProofAtlas.Nirenberg.SpatialInvariance
import ProofAtlas.Nirenberg.KazdanWarner
import ProofAtlas.Nirenberg.Dimension
import ProofAtlas.Nirenberg.Arithmetic
import ProofAtlas.Nirenberg.SharpTopology
import ProofAtlas.Nirenberg.Original
import ProofAtlas.Nirenberg.ProfileRate
import ProofAtlas.Nirenberg.SpectralLower
import ProofAtlas.Nirenberg.Noncollapse
import ProofAtlas.Nirenberg.Addition
import ProofAtlas.Nirenberg.Parseval
import ProofAtlas.Nirenberg.MetricSelection
import ProofAtlas.Nirenberg.Orthonormal
import ProofAtlas.Nirenberg.Samples
import ProofAtlas.Nirenberg.Compactness
import ProofAtlas.Nirenberg.Extrema
import ProofAtlas.Nirenberg.Spectral
import ProofAtlas.Nirenberg.Geometry

/-! Fixed checkpoint statements. Each has a checked proof so that the challenge
itself also builds without introducing axioms or holes. -/

open MeasureTheory
namespace ProofAtlas.Checkpoints

open Nirenberg in
theorem curvature {u : Sphere → ℝ} (hu : Smooth u) (c : Bool) (p : Plane) :
    gauss (density (u ∘ chart c)) p =
      Real.exp (-(2 * u (chart c p))) * (1 - lap (u ∘ chart c) p) :=
  gauss_density hu c p

open Nirenberg in
theorem reciprocal (K : Sphere → ℝ) : Prescribable K ↔ ∃ v, Solves K v :=
  prescribable_iff_solves K

open Nirenberg.Spectral Nirenberg.Spectral.Data Matrix in
theorem rayleigh {I J L : Type*} [Fintype I] [Fintype J] [Fintype L] [DecidableEq J]
    (d : Data I J L) (n : ℕ) [DecidableEq I] :
    IsGreatest {r | ∃ x : Low I n → ℝ, x ≠ 0 ∧
      r = (∑ k, d.score n (node n k) * mass (transform I n) Subtype.val x k) / (x ⬝ᵥ x)}
      (d.rho n) :=
  d.rho_rayleigh n

open scoped ENNReal NNReal

open Filter Topology

open Nirenberg Nirenberg.Samples in
theorem sampleCriterion (K : Sphere → ℝ) :
    Prescribable K ↔ ∃ (k : ℕ) (M : Bounds), ∀ T, Feasible K (1 / (k + (1:ℝ))) M T :=
  prescribable_iff_feasible K

open Nirenberg.Harmonic in
theorem compactness {C : ℝ} {u : ℕ → Coeff} (hu : ∀ n, H1Bound (u n) C) :
    ∃ f : Coeff, ∃ φ : ℕ → ℕ, StrictMono φ ∧ H1Bound f C ∧
      Tendsto (u ∘ φ) atTop (𝓝 f) ∧
      Tendsto (fun n => ∑' i, (u (φ n) i - f i) ^ 2) atTop (𝓝 0) :=
  rellich hu

open Nirenberg Nirenberg.Harmonic in
theorem eigenmodes (i : Mode) (c : Bool) (p : Plane) :
    L (Y i) c p = -eigen i * Y i (chart c p) :=
  lap_Y i c p

open Nirenberg.Harmonic Nirenberg.Surface in
theorem orthonormal (i j : Mode) :
    pairing (Yhat i) (Yhat j) = if i = j then 1 else 0 :=
  pairing_Yhat i j

open Nirenberg Nirenberg.Surface Nirenberg.Harmonic Nirenberg.Spectral.Series in
theorem selectMetrics {K : Sphere → ℝ} (hK : Smooth K) {b : ℝ} (hb : 0 ≤ b)
    (h : ∃ᶠ n in atTop, b < spectralScore K n) :
    ∃ (φ : ℕ → ℕ) (v F : ℕ → Sphere → ℝ), StrictMono φ ∧
      (∀ j, F j ∈ space (4*φ j) ∧ Solves (F j) (v j) ∧
        b < spectralScore K (φ j) ∧ spectralScore K (φ j) ≤ minimum (v j)) ∧
      Tendsto (fun j => dualSq (coefficient (F j) - coefficient K)) atTop (𝓝 0) :=
  select_metrics hK hb h

open Nirenberg Nirenberg.Surface Nirenberg.Harmonic in
theorem curvatureControl {u K : Sphere → ℝ} {b : ℝ} (hK : Smooth K)
    (h : Realizes K u) (hb : 0 ≤ b) (hf : ∀ s, b ≤ Nirenberg.reciprocal u s) :
    b ^ 4 ≤ 3 * dualSq (coefficient K) ∧
    b ^ 8 * energy (areaRatio u) ≤ 9 * dualSq (coefficient K) :=
  apriori hK h hb hf

open Nirenberg Nirenberg.Harmonic in
theorem addition (n : ℕ) (s : Sphere) :
    ∑ j : Fin (2*n+1), (Yhat ⟨n,j⟩ s)^2 = 2 * (n:ℝ) + 1 :=
  addition_diagonal n s

open scoped Pointwise

open Nirenberg Nirenberg.Harmonic in
theorem logCompactness {K : Sphere → ℝ} {F u : ℕ → Sphere → ℝ} {b : ℝ}
    (h : Family K F u b) :
    ∃ f : Coeff, ∃ φ : ℕ → ℕ, ∃ E : ℝ, StrictMono φ ∧ H1Bound f E ∧
      (∀ n, H1Bound (coefficient (u n)) E) ∧
      Tendsto (fun n => coefficient (u (φ n))) atTop (𝓝 f) ∧
      Tendsto (fun n => ∑' i, (coefficient (u (φ n)) i - f i)^2) atTop (𝓝 0) :=
  h.log_rellich

open Nirenberg Nirenberg.Harmonic in
theorem profileLimit {w K : Sphere → ℝ} {a : ℝ} (hw : Smooth w)
    (he : ∀ c p, R a w c p = K (chart c p)) :
    Tendsto (Spectral.Series.R gaunt a (coefficient w)) atTop (𝓝 (coefficient K)) :=
  profile_coeff_tendsto hw he

open Nirenberg Nirenberg.Spectral.Series in
theorem spectralLower {K : Sphere → ℝ} (hK : Smooth K) :
    beta K ≤ liminf (spectralScore K) atTop :=
  beta_le_liminf hK

open scoped ContDiff

open Nirenberg in
theorem smoothness (f : Sphere → ℝ) :
    Smooth f ↔ ∀ c : Bool, ContDiff ℝ ∞ (f ∘ chart c) :=
  smooth_iff_contDiff f

open Nirenberg Nirenberg.Harmonic Nirenberg.Spectral Nirenberg.Spectral.Series in
theorem nirenbergProblem {K : Sphere → ℝ} (hK : ∀ c : Bool, ContDiff ℝ ∞ (K ∘ chart c)) :
    (∃ u : Sphere → ℝ, (∀ c : Bool, ContDiff ℝ ∞ (u ∘ chart c)) ∧
      ∀ c : Bool, ∀ p : Plane, gauss (fun q =>
        Real.exp (2 * u (chart c q)) * 4 / (1 + q.1^2 + q.2^2)^2) p = K (chart c p)) ↔
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun n : ℕ =>
      max 0 (largest ((table gaunt (coefficient K) n).testMatrix_hermitian n) -
        (n : ℝ) * ∑ i ∈ modes (4*n), coefficient K i ^ 2 / (1 + eigen i))) atTop (𝓝 b) :=
  nirenberg hK

open Nirenberg Nirenberg.Spectral.Series in
theorem bestMetric {K : Sphere → ℝ} (hK : ∀ c : Bool, ContDiff ℝ ∞ (K ∘ chart c)) :
    Tendsto (spectralScore K) atTop (𝓝 (beta K)) ∧
    (0 < beta K → IsGreatest
      {m | ∃ u : Sphere → ℝ, Realizes K u ∧ m = sInf (Set.range fun s => Real.exp (-u s))}
      (beta K)) :=
  optimal_floor hK

open Nirenberg Nirenberg.Spectral.Series in
theorem spectralLimit {K : Sphere → ℝ} (hK : Smooth K) :
    Tendsto (spectralScore K) atTop (𝓝 (beta K)) ∧
    (Prescribable K ↔ 0 < beta K) ∧
    (0 < beta K → ∃ v, Solves K v ∧ minimum v = beta K) :=
  spectral_characterization hK

open Nirenberg Nirenberg.Harmonic in
theorem metricCompactness {K : Sphere → ℝ} {F w : ℕ → Sphere → ℝ} {b : ℝ}
    (hK : Smooth K) (hw : ∀ n, Solves (F n) (w n))
    (hb : 0 < b) (hf : ∀ n s, b ≤ w n s)
    (ht : Tendsto (fun n => dualSq (coefficient (F n) - coefficient K)) atTop (𝓝 0)) :
    ∃ v, Solves K v ∧ (∀ s, b ≤ v s) ∧
      (∀ t : ℝ, 0 < t → (∀ᶠ n in atTop, ∀ s, t ≤ w n s) → ∀ s, t ≤ v s) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => h1Sq (coefficient (logFactor (w (φ n))) - coefficient (logFactor v)))
          atTop (𝓝 0) :=
  metric_compactness hK hw hb hf ht

open Nirenberg Nirenberg.Harmonic Nirenberg.Spectral Nirenberg.Spectral.Series in
theorem profileRate {n : ℕ} {a C : ℝ} {w K : Sphere → ℝ}
    (hw : Smooth w) (he : ∀ c p, Nirenberg.R a w c p = K (chart c p))
    (hC : 1 ≤ C) (hb : H2Bound (coefficient w) (C^2-a^2)) (hn : 64*C^2 ≤ n) :
    a^2 - 10^21 * C^8 * Coherent.harmonic n / n ≤ score gaunt (coefficient K) n :=
  profile_rate hw he hC hb hn

open Nirenberg.Harmonic in
theorem exactIntegrals (i p q : Mode) :
    gaunt i p q = (Exact.triple i p q:ℝ) /
      (Real.sqrt (Exact.square i) * Real.sqrt (Exact.square p) * Real.sqrt (Exact.square q)) :=
  Exact.gaunt_eq i p q

open Nirenberg.Harmonic in
theorem algebraicConstants (i p q : Mode) : IsAlgebraic ℚ (gaunt i p q) :=
  Exact.gaunt_algebraic i p q

open Nirenberg Nirenberg.Harmonic Nirenberg.Spectral.Series in
theorem affineMatrix (n : ℕ) (K : Sphere → ℝ) (x y : Arithmetic.Row n) :
    (table gaunt (coefficient K) n).testMatrix n x y =
      Arithmetic.fixed n x y + ∑ i, Arithmetic.linear n i x y * coefficient K (incl i) :=
  Arithmetic.matrix_affine n K x y

open Nirenberg Nirenberg.Surface Nirenberg.Spectral Nirenberg.Spectral.Series in
theorem finiteObstructions {K : Sphere → ℝ} {b B : ℝ} (hK : Smooth K) (hb : 0 < b)
    (hB : max 1 (Real.sqrt (pairing K K)) ≤ B) :
    b ≤ beta K ↔
      ∀ t : ℚ, 0 < t → (t:ℝ) < b → ∀ n : ℕ, 64 * testC b B t ^ 2 ≤ n →
        (t:ℝ) - 10^21 * testC b B t ^ 8 * Coherent.harmonic n / n ≤ spectralScore K n :=
  finite_obstructions hK hb hB

open Nirenberg Nirenberg.Surface Nirenberg.Spectral in
theorem principalMinors {K : Sphere → ℝ} {B : ℝ} (hK : Smooth K)
    (hB : max 1 (Real.sqrt (pairing K K)) ≤ B) :
    Prescribable K ↔
      ∃ j : ℕ, let b := 1 / ((j:ℝ)+1)
        ∀ t : ℚ, 0 < t → (t:ℝ) < b → ∀ n : ℕ, 64 * testC b B t ^ 2 ≤ n →
          let r := (t:ℝ) - 10^21 * testC b B t ^ 8 * Coherent.harmonic n / n
          0 < r → ¬ PositiveMinors (shiftedTest K n r) :=
  prescribable_iff_minors hK hB

open Nirenberg Nirenberg.Interpolation in
theorem allCutoffs {K : Sphere → ℝ} {b : ℝ} (hK : Smooth K) (hb : 0 < b) (L : ℕ) :
    ∃ F v, Match K b L F v :=
  exact_match hK hb L

open Nirenberg Nirenberg.Interpolation in
theorem prescribedConstant {K : Sphere → ℝ} {b c : ℝ} (hK : Smooth K) (hb : 0 < b)
    (hbc : b < c) (hc : ∀ s, K s < c^2) :
    ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ᶠ L in atTop, ∃ F v, Match K b L F v ∧
      roundNorm F ≤ B * L ∧ ∀ s, |v s - c| ≤ R / (L:ℝ) :=
  prescribed_constant hK hb hbc hc

open Nirenberg Nirenberg.Interpolation in
theorem interpolationCost {K : Sphere → ℝ} {b : ℝ} (hK : Smooth K) (hb : 0 < b) :
    (∀ L : ℕ, (costs K b L).Nonempty) ∧
    (b ≤ beta K → Tendsto (cost K b) atTop (𝓝 (roundNorm K))) ∧
    (beta K < b → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ L in atTop,
      A * L ≤ cost K b L ∧ cost K b L ≤ B * L) :=
  interpolation_cost hK hb

open Nirenberg Nirenberg.Interpolation in
theorem sharpTopology {b : ℝ} (hb : 0 < b) :
    (∀ K, ∀ hK : Smooth K, negative zero_le_one hK ∈ closure (atFloor zero_le_one b) ↔
      ∃ v, Solves K v ∧ ∀ q, b ≤ v q) ∧
    (∀ s, ∀ hs : 1 < s, closure (atFloor (zero_le_one.trans hs.le) b) = Set.univ) :=
  sharp_topology hb

open Nirenberg.Spectral Nirenberg.Spectral.Data in
theorem matrixSize (n : ℕ) :
    Fintype.card (Low (Coherent.Mode n) n) = (n^3 + ((n+1)^2+1)).choose ((n+1)^2+1) :=
  hermite_dimension n

open Nirenberg Nirenberg.Harmonic in
theorem heightObstruction (a ε : ℝ) (hε : ε ≠ 0) :
    ¬Prescribable (fun s => a + ε * z s) :=
  Height.no_affine_height a ε hε

open Nirenberg Nirenberg.Spectral.Series in
theorem firstScore (K : Sphere → ℝ) : spectralScore K 1 = 0 :=
  score_one_zero K

open Nirenberg Nirenberg.Harmonic Nirenberg.Interpolation Nirenberg.HeightCheck in
theorem negativeMatch :
    Match (fun _ => -1) 1 1 (Nirenberg.Interpolation.curvature v) v ∧
      1 < minimum v ∧ ¬Prescribable (fun _ => -1) :=
  example_match

open Nirenberg Nirenberg.Harmonic Nirenberg.Harmonic.Spatial Nirenberg.Spectral.Series in
theorem sphereRotation (U : Orthogonal) {K : Sphere → ℝ} (hK : Continuous K) (n : ℕ) :
    ((table gaunt (coefficient (K ∘ rotate U)) n).testMatrix_hermitian n).eigenvalues =
      ((table gaunt (coefficient K) n).testMatrix_hermitian n).eigenvalues :=
  eigenvalues_rotate U hK n

open Nirenberg Set in
theorem minimumDilation {K : Sphere → ℝ} (hK : ∀ c : Bool, ContDiff ℝ ∞ (K ∘ chart c))
    (hb : 0 < beta K) :
    IsLeast {D : ℝ | ∃ u, Realizes K u ∧ IsGreatest (range fun s => Real.exp (u s)) D}
      (beta K)⁻¹ :=
  least_dilation hK hb

open Nirenberg Nirenberg.Harmonic Nirenberg.Spectral.Series in
theorem roundCertificate :
    3/4 ≤ (table gaunt (coefficient (fun _ => 1)) 64).rho 64 :=
  Spectral.Round.round_three_quarters

open Nirenberg.Harmonic Nirenberg.Spectral Nirenberg.Spectral.First in
theorem firstMatrix :
    ((Series.table gaunt (coefficient (fun _ => 0)) 1).testMatrix 1).submatrix
      firstOrder firstOrder =
    (-1 / 154791 : ℝ) • Matrix.diagonal
      ![51543048, 280717266, 209029776, 60413776, 60413776, 60413776] :=
  matrix_exact

end ProofAtlas.Checkpoints
