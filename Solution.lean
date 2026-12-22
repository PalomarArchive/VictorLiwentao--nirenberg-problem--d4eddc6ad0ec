import ProofAtlas

namespace ProofAtlas.Checkpoints

alias curvature := Nirenberg.gauss_density
alias reciprocal := Nirenberg.prescribable_iff_solves
alias rayleigh := Nirenberg.Spectral.Data.rho_rayleigh
alias sampleCriterion := Nirenberg.Samples.prescribable_iff_feasible
alias compactness := Nirenberg.Harmonic.rellich
alias eigenmodes := Nirenberg.Harmonic.lap_Y
alias orthonormal := Nirenberg.Harmonic.pairing_Yhat
alias selectMetrics := Nirenberg.Spectral.Series.select_metrics
alias curvatureControl := Nirenberg.Harmonic.apriori
alias addition := Nirenberg.Harmonic.addition_diagonal
alias logCompactness := Nirenberg.Family.log_rellich
alias profileLimit := Nirenberg.Harmonic.profile_coeff_tendsto
alias spectralLower := Nirenberg.Spectral.Series.beta_le_liminf
alias smoothness := Nirenberg.smooth_iff_contDiff
alias nirenbergProblem := Nirenberg.nirenberg
alias bestMetric := Nirenberg.optimal_floor
alias spectralLimit := Nirenberg.Spectral.Series.spectral_characterization
alias metricCompactness := Nirenberg.metric_compactness
alias profileRate := Nirenberg.Spectral.Series.profile_rate
alias exactIntegrals := Nirenberg.Harmonic.Exact.gaunt_eq
alias algebraicConstants := Nirenberg.Harmonic.Exact.gaunt_algebraic
alias affineMatrix := Nirenberg.Arithmetic.matrix_affine
alias finiteObstructions := Nirenberg.finite_obstructions
alias principalMinors := Nirenberg.prescribable_iff_minors
alias allCutoffs := Nirenberg.Interpolation.exact_match
alias prescribedConstant := Nirenberg.Interpolation.prescribed_constant
alias interpolationCost := Nirenberg.Interpolation.interpolation_cost
alias sharpTopology := Nirenberg.Interpolation.sharp_topology
alias matrixSize := Nirenberg.Spectral.hermite_dimension
alias heightObstruction := Nirenberg.Height.no_affine_height
alias firstScore := Nirenberg.Spectral.Series.score_one_zero
alias negativeMatch := Nirenberg.HeightCheck.example_match
alias sphereRotation := Nirenberg.Harmonic.Spatial.eigenvalues_rotate
alias minimumDilation := Nirenberg.least_dilation
alias roundCertificate := Nirenberg.Spectral.Round.round_three_quarters
alias firstMatrix := Nirenberg.Spectral.First.matrix_exact

end ProofAtlas.Checkpoints
