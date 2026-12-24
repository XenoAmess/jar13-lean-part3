module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice22
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice22Parent07 : Rows := [2032, 2032, 2032, 1792, 0, 0, 0, 0, 0, 0, 0]

theorem slice22Parent07_original_address : Slice22Parents[7]? = some slice22Parent07 := rfl

#print axioms slice22Parent07_original_address

theorem slice22Parent07_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent07 0).all (fun inserted =>
      (parentRouteKeys slice22Parent07 Slice22Routes).contains
        (candidateKey slice22Parent07 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent07 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent07_pin00_coverage

theorem slice22Parent07_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent07 1).all (fun inserted =>
      (parentRouteKeys slice22Parent07 Slice22Routes).contains
        (candidateKey slice22Parent07 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent07 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent07_pin01_coverage

theorem slice22Parent07_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent07 2).all (fun inserted =>
      (parentRouteKeys slice22Parent07 Slice22Routes).contains
        (candidateKey slice22Parent07 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent07 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent07_pin02_coverage

theorem slice22Parent07_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent07 3).all (fun inserted =>
      (parentRouteKeys slice22Parent07 Slice22Routes).contains
        (candidateKey slice22Parent07 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent07 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent07_pin03_coverage

theorem slice22Parent07_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent07 4).all (fun inserted =>
      (parentRouteKeys slice22Parent07 Slice22Routes).contains
        (candidateKey slice22Parent07 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent07 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent07_pin04_coverage

theorem slice22Parent07_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent07 5).all (fun inserted =>
      (parentRouteKeys slice22Parent07 Slice22Routes).contains
        (candidateKey slice22Parent07 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent07 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent07_pin05_coverage

theorem slice22Parent07_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent07 6).all (fun inserted =>
      (parentRouteKeys slice22Parent07 Slice22Routes).contains
        (candidateKey slice22Parent07 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent07 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent07_pin06_coverage

theorem slice22Parent07_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent07 7).all (fun inserted =>
      (parentRouteKeys slice22Parent07 Slice22Routes).contains
        (candidateKey slice22Parent07 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent07 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent07_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
