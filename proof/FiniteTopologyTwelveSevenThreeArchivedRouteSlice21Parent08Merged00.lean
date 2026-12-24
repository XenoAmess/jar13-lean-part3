module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice21
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice21Parent08 : Rows := [2032, 2032, 1920, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice21Parent08_original_address : Slice21Parents[8]? = some slice21Parent08 := rfl

#print axioms slice21Parent08_original_address

theorem slice21Parent08_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent08 0).all (fun inserted =>
      (parentRouteKeys slice21Parent08 Slice21Routes).contains
        (candidateKey slice21Parent08 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent08 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent08_pin00_coverage

theorem slice21Parent08_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent08 1).all (fun inserted =>
      (parentRouteKeys slice21Parent08 Slice21Routes).contains
        (candidateKey slice21Parent08 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent08 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent08_pin01_coverage

theorem slice21Parent08_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent08 2).all (fun inserted =>
      (parentRouteKeys slice21Parent08 Slice21Routes).contains
        (candidateKey slice21Parent08 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent08 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent08_pin02_coverage

theorem slice21Parent08_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent08 3).all (fun inserted =>
      (parentRouteKeys slice21Parent08 Slice21Routes).contains
        (candidateKey slice21Parent08 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent08 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent08_pin03_coverage

theorem slice21Parent08_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent08 4).all (fun inserted =>
      (parentRouteKeys slice21Parent08 Slice21Routes).contains
        (candidateKey slice21Parent08 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent08 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent08_pin04_coverage

theorem slice21Parent08_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent08 5).all (fun inserted =>
      (parentRouteKeys slice21Parent08 Slice21Routes).contains
        (candidateKey slice21Parent08 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent08 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent08_pin05_coverage

theorem slice21Parent08_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent08 6).all (fun inserted =>
      (parentRouteKeys slice21Parent08 Slice21Routes).contains
        (candidateKey slice21Parent08 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent08 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent08_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
