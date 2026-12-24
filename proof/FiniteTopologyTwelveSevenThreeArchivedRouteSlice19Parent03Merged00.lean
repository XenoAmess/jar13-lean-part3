module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice19Parent03 : Rows := [2032, 2016, 2033, 2034, 0, 0, 0, 0, 0, 0, 0]

theorem slice19Parent03_original_address : Slice19Parents[3]? = some slice19Parent03 := rfl

#print axioms slice19Parent03_original_address

theorem slice19Parent03_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent03 0).all (fun inserted =>
      (parentRouteKeys slice19Parent03 Slice19Routes).contains
        (candidateKey slice19Parent03 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent03 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent03_pin00_coverage

theorem slice19Parent03_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent03 1).all (fun inserted =>
      (parentRouteKeys slice19Parent03 Slice19Routes).contains
        (candidateKey slice19Parent03 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent03 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent03_pin01_coverage

theorem slice19Parent03_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent03 2).all (fun inserted =>
      (parentRouteKeys slice19Parent03 Slice19Routes).contains
        (candidateKey slice19Parent03 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent03 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent03_pin02_coverage

theorem slice19Parent03_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent03 3).all (fun inserted =>
      (parentRouteKeys slice19Parent03 Slice19Routes).contains
        (candidateKey slice19Parent03 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent03 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent03_pin03_coverage

theorem slice19Parent03_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent03 4).all (fun inserted =>
      (parentRouteKeys slice19Parent03 Slice19Routes).contains
        (candidateKey slice19Parent03 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent03 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent03_pin04_coverage

theorem slice19Parent03_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent03 5).all (fun inserted =>
      (parentRouteKeys slice19Parent03 Slice19Routes).contains
        (candidateKey slice19Parent03 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent03 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent03_pin05_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
