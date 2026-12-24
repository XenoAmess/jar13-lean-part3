module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice22
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice22Parent08 : Rows := [2032, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0]

theorem slice22Parent08_original_address : Slice22Parents[8]? = some slice22Parent08 := rfl

#print axioms slice22Parent08_original_address

theorem slice22Parent08_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent08 0).all (fun inserted =>
      (parentRouteKeys slice22Parent08 Slice22Routes).contains
        (candidateKey slice22Parent08 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent08 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent08_pin00_coverage

theorem slice22Parent08_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent08 1).all (fun inserted =>
      (parentRouteKeys slice22Parent08 Slice22Routes).contains
        (candidateKey slice22Parent08 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent08 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent08_pin01_coverage

theorem slice22Parent08_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent08 2).all (fun inserted =>
      (parentRouteKeys slice22Parent08 Slice22Routes).contains
        (candidateKey slice22Parent08 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent08 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent08_pin02_coverage

theorem slice22Parent08_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent08 3).all (fun inserted =>
      (parentRouteKeys slice22Parent08 Slice22Routes).contains
        (candidateKey slice22Parent08 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent08 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent08_pin03_coverage

theorem slice22Parent08_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent08 4).all (fun inserted =>
      (parentRouteKeys slice22Parent08 Slice22Routes).contains
        (candidateKey slice22Parent08 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent08 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent08_pin04_coverage

theorem slice22Parent08_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent08 5).all (fun inserted =>
      (parentRouteKeys slice22Parent08 Slice22Routes).contains
        (candidateKey slice22Parent08 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent08 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent08_pin05_coverage

theorem slice22Parent08_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent08 6).all (fun inserted =>
      (parentRouteKeys slice22Parent08 Slice22Routes).contains
        (candidateKey slice22Parent08 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent08 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent08_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
