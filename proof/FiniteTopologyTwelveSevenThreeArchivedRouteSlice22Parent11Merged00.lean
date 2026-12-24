module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice22
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice22Parent11 : Rows := [2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0]

theorem slice22Parent11_original_address : Slice22Parents[11]? = some slice22Parent11 := rfl

#print axioms slice22Parent11_original_address

theorem slice22Parent11_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent11 0).all (fun inserted =>
      (parentRouteKeys slice22Parent11 Slice22Routes).contains
        (candidateKey slice22Parent11 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent11 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent11_pin00_coverage

theorem slice22Parent11_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent11 1).all (fun inserted =>
      (parentRouteKeys slice22Parent11 Slice22Routes).contains
        (candidateKey slice22Parent11 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent11 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent11_pin01_coverage

theorem slice22Parent11_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent11 2).all (fun inserted =>
      (parentRouteKeys slice22Parent11 Slice22Routes).contains
        (candidateKey slice22Parent11 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent11 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent11_pin02_coverage

theorem slice22Parent11_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent11 3).all (fun inserted =>
      (parentRouteKeys slice22Parent11 Slice22Routes).contains
        (candidateKey slice22Parent11 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent11 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent11_pin03_coverage

theorem slice22Parent11_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent11 4).all (fun inserted =>
      (parentRouteKeys slice22Parent11 Slice22Routes).contains
        (candidateKey slice22Parent11 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent11 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent11_pin04_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
