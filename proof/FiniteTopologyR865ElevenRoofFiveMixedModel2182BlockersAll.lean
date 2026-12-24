module

public import FiniteTopologyR865ElevenRoofFiveMixedModel2182Blockers000To004
public import FiniteTopologyR865ElevenRoofFiveMixedModel2182Blockers004To008
public import FiniteTopologyR865ElevenRoofFiveMixedModel2182Blockers008To012
public import FiniteTopologyR865ElevenRoofFiveMixedModel2182Blockers012To016
public import FiniteTopologyR865ElevenRoofFiveMixedModel2182Blockers016To020

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2182

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2182
