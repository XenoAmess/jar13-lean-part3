module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice22
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice22Parent10 : Rows := [2032, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0]

theorem slice22Parent10_original_address : Slice22Parents[10]? = some slice22Parent10 := rfl

#print axioms slice22Parent10_original_address

theorem slice22Parent10_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent10 0).all (fun inserted =>
      (parentRouteKeys slice22Parent10 Slice22Routes).contains
        (candidateKey slice22Parent10 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent10 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent10_pin00_coverage

theorem slice22Parent10_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent10 1).all (fun inserted =>
      (parentRouteKeys slice22Parent10 Slice22Routes).contains
        (candidateKey slice22Parent10 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent10 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent10_pin01_coverage

theorem slice22Parent10_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent10 2).all (fun inserted =>
      (parentRouteKeys slice22Parent10 Slice22Routes).contains
        (candidateKey slice22Parent10 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent10 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent10_pin02_coverage

theorem slice22Parent10_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent10 3).all (fun inserted =>
      (parentRouteKeys slice22Parent10 Slice22Routes).contains
        (candidateKey slice22Parent10 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent10 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent10_pin03_coverage

theorem slice22Parent10_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent10 4).all (fun inserted =>
      (parentRouteKeys slice22Parent10 Slice22Routes).contains
        (candidateKey slice22Parent10 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent10 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent10_pin04_coverage

theorem slice22Parent10_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent10 5).all (fun inserted =>
      (parentRouteKeys slice22Parent10 Slice22Routes).contains
        (candidateKey slice22Parent10 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent10 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent10_pin05_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
