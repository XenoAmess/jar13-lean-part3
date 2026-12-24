module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice19Parent15 : Rows := [2032, 2032, 1008, 1024, 0, 0, 0, 0, 0, 0, 0]

theorem slice19Parent15_original_address : Slice19Parents[15]? = some slice19Parent15 := rfl

#print axioms slice19Parent15_original_address

theorem slice19Parent15_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent15 0).all (fun inserted =>
      (parentRouteKeys slice19Parent15 Slice19Routes).contains
        (candidateKey slice19Parent15 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent15 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent15_pin00_coverage

theorem slice19Parent15_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent15 1).all (fun inserted =>
      (parentRouteKeys slice19Parent15 Slice19Routes).contains
        (candidateKey slice19Parent15 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent15 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent15_pin01_coverage

theorem slice19Parent15_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent15 2).all (fun inserted =>
      (parentRouteKeys slice19Parent15 Slice19Routes).contains
        (candidateKey slice19Parent15 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent15 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent15_pin02_coverage

theorem slice19Parent15_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent15 3).all (fun inserted =>
      (parentRouteKeys slice19Parent15 Slice19Routes).contains
        (candidateKey slice19Parent15 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent15 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent15_pin03_coverage

theorem slice19Parent15_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent15 4).all (fun inserted =>
      (parentRouteKeys slice19Parent15 Slice19Routes).contains
        (candidateKey slice19Parent15 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent15 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent15_pin04_coverage

theorem slice19Parent15_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent15 5).all (fun inserted =>
      (parentRouteKeys slice19Parent15 Slice19Routes).contains
        (candidateKey slice19Parent15 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent15 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent15_pin05_coverage

theorem slice19Parent15_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent15 6).all (fun inserted =>
      (parentRouteKeys slice19Parent15 Slice19Routes).contains
        (candidateKey slice19Parent15 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent15 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent15_pin06_coverage

theorem slice19Parent15_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent15 7).all (fun inserted =>
      (parentRouteKeys slice19Parent15 Slice19Routes).contains
        (candidateKey slice19Parent15 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent15 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent15_pin07_coverage

theorem slice19Parent15_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent15 8).all (fun inserted =>
      (parentRouteKeys slice19Parent15 Slice19Routes).contains
        (candidateKey slice19Parent15 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent15 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent15_pin08_coverage

theorem slice19Parent15_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent15 9).all (fun inserted =>
      (parentRouteKeys slice19Parent15 Slice19Routes).contains
        (candidateKey slice19Parent15 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent15 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent15_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
