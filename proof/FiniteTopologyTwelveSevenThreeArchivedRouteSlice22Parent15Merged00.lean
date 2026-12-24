module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice22
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice22Parent15 : Rows := [2032, 2032, 2033, 2034, 0, 0, 0, 0, 0, 0, 0]

theorem slice22Parent15_original_address : Slice22Parents[15]? = some slice22Parent15 := rfl

#print axioms slice22Parent15_original_address

theorem slice22Parent15_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent15 0).all (fun inserted =>
      (parentRouteKeys slice22Parent15 Slice22Routes).contains
        (candidateKey slice22Parent15 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent15 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent15_pin00_coverage

theorem slice22Parent15_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent15 1).all (fun inserted =>
      (parentRouteKeys slice22Parent15 Slice22Routes).contains
        (candidateKey slice22Parent15 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent15 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent15_pin01_coverage

theorem slice22Parent15_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent15 2).all (fun inserted =>
      (parentRouteKeys slice22Parent15 Slice22Routes).contains
        (candidateKey slice22Parent15 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent15 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent15_pin02_coverage

theorem slice22Parent15_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent15 3).all (fun inserted =>
      (parentRouteKeys slice22Parent15 Slice22Routes).contains
        (candidateKey slice22Parent15 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent15 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent15_pin03_coverage

theorem slice22Parent15_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent15 4).all (fun inserted =>
      (parentRouteKeys slice22Parent15 Slice22Routes).contains
        (candidateKey slice22Parent15 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent15 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent15_pin04_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
