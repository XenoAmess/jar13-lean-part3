module

public import FiniteTopologyR865ElevenRoofFourMixedDonor00Blockers000To003
public import FiniteTopologyR865ElevenRoofFourMixedDonor00Blockers003To006
public import FiniteTopologyR865ElevenRoofFourMixedDonor00Blockers006To009
public import FiniteTopologyR865ElevenRoofFourMixedDonor00Blockers009To012
public import FiniteTopologyR865ElevenRoofFourMixedDonor00Blockers012To015
public import FiniteTopologyR865ElevenRoofFourMixedDonor00Blockers015To018

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00
