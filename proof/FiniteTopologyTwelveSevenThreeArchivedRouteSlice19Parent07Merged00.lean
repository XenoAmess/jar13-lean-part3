module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice19Parent07 : Rows := [2032, 2032, 448, 1536, 0, 0, 0, 0, 0, 0, 0]

theorem slice19Parent07_original_address : Slice19Parents[7]? = some slice19Parent07 := rfl

#print axioms slice19Parent07_original_address

theorem slice19Parent07_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent07 0).all (fun inserted =>
      (parentRouteKeys slice19Parent07 Slice19Routes).contains
        (candidateKey slice19Parent07 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent07 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent07_pin00_coverage

theorem slice19Parent07_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent07 1).all (fun inserted =>
      (parentRouteKeys slice19Parent07 Slice19Routes).contains
        (candidateKey slice19Parent07 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent07 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent07_pin01_coverage

theorem slice19Parent07_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent07 2).all (fun inserted =>
      (parentRouteKeys slice19Parent07 Slice19Routes).contains
        (candidateKey slice19Parent07 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent07 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent07_pin02_coverage

theorem slice19Parent07_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent07 3).all (fun inserted =>
      (parentRouteKeys slice19Parent07 Slice19Routes).contains
        (candidateKey slice19Parent07 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent07 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent07_pin03_coverage

theorem slice19Parent07_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent07 4).all (fun inserted =>
      (parentRouteKeys slice19Parent07 Slice19Routes).contains
        (candidateKey slice19Parent07 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent07 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent07_pin04_coverage

theorem slice19Parent07_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent07 5).all (fun inserted =>
      (parentRouteKeys slice19Parent07 Slice19Routes).contains
        (candidateKey slice19Parent07 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent07 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent07_pin05_coverage

theorem slice19Parent07_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent07 6).all (fun inserted =>
      (parentRouteKeys slice19Parent07 Slice19Routes).contains
        (candidateKey slice19Parent07 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent07 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent07_pin06_coverage

theorem slice19Parent07_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent07 7).all (fun inserted =>
      (parentRouteKeys slice19Parent07 Slice19Routes).contains
        (candidateKey slice19Parent07 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent07 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent07_pin07_coverage

theorem slice19Parent07_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent07 8).all (fun inserted =>
      (parentRouteKeys slice19Parent07 Slice19Routes).contains
        (candidateKey slice19Parent07 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent07 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent07_pin08_coverage

theorem slice19Parent07_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent07 9).all (fun inserted =>
      (parentRouteKeys slice19Parent07 Slice19Routes).contains
        (candidateKey slice19Parent07 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent07 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent07_pin09_coverage

theorem slice19Parent07_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent07 10).all (fun inserted =>
      (parentRouteKeys slice19Parent07 Slice19Routes).contains
        (candidateKey slice19Parent07 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent07 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent07_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
