module

public meta import ProofAtlas.Nirenberg.RationalModes

/- Exact spherical integrals for #259. The zonal polynomial of degree
two is z²−1/3. The mixed fourth moment uses two different axes. -/
section
open ProofAtlas.Nirenberg.Harmonic.Exact
#guard moment [] == 1
#guard moment [0,1,1] == 0
#guard moment [0,0,1,1] == 1/15
#guard square ⟨1,1⟩ == 1/3
#guard square ⟨2,0⟩ == 4/45
#guard triple ⟨2,0⟩ ⟨1,0⟩ ⟨1,0⟩ == 4/45
#guard triple ⟨2,0⟩ ⟨1,1⟩ ⟨1,1⟩ == -2/45
end
