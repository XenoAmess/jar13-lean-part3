module

public import FiniteTopologyR865ElevenRoofFourMixedModel17234Blockers000To003
public import FiniteTopologyR865ElevenRoofFourMixedModel17234Blockers003To006
public import FiniteTopologyR865ElevenRoofFourMixedModel17234Blockers006To009
public import FiniteTopologyR865ElevenRoofFourMixedModel17234Blockers009To012
public import FiniteTopologyR865ElevenRoofFourMixedModel17234Blockers012To015
public import FiniteTopologyR865ElevenRoofFourMixedModel17234Blockers015To018
public import FiniteTopologyR865ElevenRoofFourMixedModel17234Blockers018To021
public import FiniteTopologyR865ElevenRoofFourMixedModel17234Blockers021To023

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17234

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17234
