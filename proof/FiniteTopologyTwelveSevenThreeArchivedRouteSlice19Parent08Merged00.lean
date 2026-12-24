module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice19Parent08 : Rows := [2032, 2032, 480, 1536, 0, 0, 0, 0, 0, 0, 0]

theorem slice19Parent08_original_address : Slice19Parents[8]? = some slice19Parent08 := rfl

#print axioms slice19Parent08_original_address

theorem slice19Parent08_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent08 0).all (fun inserted =>
      (parentRouteKeys slice19Parent08 Slice19Routes).contains
        (candidateKey slice19Parent08 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent08 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent08_pin00_coverage

theorem slice19Parent08_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent08 1).all (fun inserted =>
      (parentRouteKeys slice19Parent08 Slice19Routes).contains
        (candidateKey slice19Parent08 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent08 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent08_pin01_coverage

theorem slice19Parent08_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent08 2).all (fun inserted =>
      (parentRouteKeys slice19Parent08 Slice19Routes).contains
        (candidateKey slice19Parent08 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent08 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent08_pin02_coverage

theorem slice19Parent08_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent08 3).all (fun inserted =>
      (parentRouteKeys slice19Parent08 Slice19Routes).contains
        (candidateKey slice19Parent08 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent08 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent08_pin03_coverage

theorem slice19Parent08_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent08 4).all (fun inserted =>
      (parentRouteKeys slice19Parent08 Slice19Routes).contains
        (candidateKey slice19Parent08 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent08 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent08_pin04_coverage

theorem slice19Parent08_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent08 5).all (fun inserted =>
      (parentRouteKeys slice19Parent08 Slice19Routes).contains
        (candidateKey slice19Parent08 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent08 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent08_pin05_coverage

theorem slice19Parent08_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent08 6).all (fun inserted =>
      (parentRouteKeys slice19Parent08 Slice19Routes).contains
        (candidateKey slice19Parent08 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent08 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent08_pin06_coverage

theorem slice19Parent08_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent08 7).all (fun inserted =>
      (parentRouteKeys slice19Parent08 Slice19Routes).contains
        (candidateKey slice19Parent08 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent08 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent08_pin07_coverage

theorem slice19Parent08_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent08 8).all (fun inserted =>
      (parentRouteKeys slice19Parent08 Slice19Routes).contains
        (candidateKey slice19Parent08 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent08 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent08_pin08_coverage

theorem slice19Parent08_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent08 9).all (fun inserted =>
      (parentRouteKeys slice19Parent08 Slice19Routes).contains
        (candidateKey slice19Parent08 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent08 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent08_pin09_coverage

theorem slice19Parent08_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent08 10).all (fun inserted =>
      (parentRouteKeys slice19Parent08 Slice19Routes).contains
        (candidateKey slice19Parent08 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent08 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent08_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
