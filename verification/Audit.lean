import Solution
import Lean.Util.CollectAxioms

#print axioms ProofAtlas.Checkpoints.curvature
#print axioms ProofAtlas.Checkpoints.reciprocal
#print axioms ProofAtlas.Checkpoints.rayleigh
#print axioms ProofAtlas.Checkpoints.sampleCriterion
#print axioms ProofAtlas.Checkpoints.compactness
#print axioms ProofAtlas.Checkpoints.eigenmodes
#print axioms ProofAtlas.Checkpoints.orthonormal
#print axioms ProofAtlas.Checkpoints.selectMetrics
#print axioms ProofAtlas.Checkpoints.curvatureControl
#print axioms ProofAtlas.Checkpoints.addition
#print axioms ProofAtlas.Checkpoints.logCompactness
#print axioms ProofAtlas.Checkpoints.profileLimit
#print axioms ProofAtlas.Checkpoints.spectralLower
#print axioms ProofAtlas.Checkpoints.smoothness
#print axioms ProofAtlas.Checkpoints.nirenbergProblem
#print axioms ProofAtlas.Checkpoints.bestMetric
#print axioms ProofAtlas.Checkpoints.spectralLimit
#print axioms ProofAtlas.Checkpoints.metricCompactness
#print axioms ProofAtlas.Checkpoints.profileRate
#print axioms ProofAtlas.Checkpoints.exactIntegrals
#print axioms ProofAtlas.Checkpoints.algebraicConstants
#print axioms ProofAtlas.Checkpoints.affineMatrix
#print axioms ProofAtlas.Checkpoints.finiteObstructions
#print axioms ProofAtlas.Checkpoints.principalMinors
#print axioms ProofAtlas.Checkpoints.allCutoffs
#print axioms ProofAtlas.Checkpoints.prescribedConstant
#print axioms ProofAtlas.Checkpoints.interpolationCost
#print axioms ProofAtlas.Checkpoints.sharpTopology
#print axioms ProofAtlas.Checkpoints.matrixSize
#print axioms ProofAtlas.Checkpoints.heightObstruction
#print axioms ProofAtlas.Checkpoints.firstScore
#print axioms ProofAtlas.Checkpoints.negativeMatch
#print axioms ProofAtlas.Checkpoints.sphereRotation
#print axioms ProofAtlas.Checkpoints.minimumDilation
#print axioms ProofAtlas.Checkpoints.roundCertificate
#print axioms ProofAtlas.Checkpoints.firstMatrix

-- Check all declarations by defining module, including private auxiliaries.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := env.header.moduleNames
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := modules[idx.toNat]!
    if (`ProofAtlas).isPrefixOf mod || mod == `Solution || mod == `Challenge then
      count := count + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} in {mod} depends on unexpected axiom {ax}"
  if count == 0 then throwError "Empty project audit"
  logInfo m!"Checked {count} project declarations"
