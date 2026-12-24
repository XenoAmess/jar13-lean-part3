module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice19Parent01 : Rows := [2032, 1984, 2033, 2034, 0, 0, 0, 0, 0, 0, 0]

theorem slice19Parent01_original_address : Slice19Parents[1]? = some slice19Parent01 := rfl

#print axioms slice19Parent01_original_address

theorem slice19Parent01_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent01 0).all (fun inserted =>
      (parentRouteKeys slice19Parent01 Slice19Routes).contains
        (candidateKey slice19Parent01 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent01 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent01_pin00_coverage

theorem slice19Parent01_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent01 1).all (fun inserted =>
      (parentRouteKeys slice19Parent01 Slice19Routes).contains
        (candidateKey slice19Parent01 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent01 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent01_pin01_coverage

theorem slice19Parent01_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent01 2).all (fun inserted =>
      (parentRouteKeys slice19Parent01 Slice19Routes).contains
        (candidateKey slice19Parent01 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent01 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent01_pin02_coverage

theorem slice19Parent01_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent01 3).all (fun inserted =>
      (parentRouteKeys slice19Parent01 Slice19Routes).contains
        (candidateKey slice19Parent01 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent01 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent01_pin03_coverage

theorem slice19Parent01_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent01 4).all (fun inserted =>
      (parentRouteKeys slice19Parent01 Slice19Routes).contains
        (candidateKey slice19Parent01 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent01 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent01_pin04_coverage

theorem slice19Parent01_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent01 5).all (fun inserted =>
      (parentRouteKeys slice19Parent01 Slice19Routes).contains
        (candidateKey slice19Parent01 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent01 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent01_pin05_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
