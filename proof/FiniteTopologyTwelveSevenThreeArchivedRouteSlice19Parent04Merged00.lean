module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice19Parent04 : Rows := [2032, 2032, 224, 1792, 0, 0, 0, 0, 0, 0, 0]

theorem slice19Parent04_original_address : Slice19Parents[4]? = some slice19Parent04 := rfl

#print axioms slice19Parent04_original_address

theorem slice19Parent04_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent04 0).all (fun inserted =>
      (parentRouteKeys slice19Parent04 Slice19Routes).contains
        (candidateKey slice19Parent04 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent04 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent04_pin00_coverage

theorem slice19Parent04_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent04 1).all (fun inserted =>
      (parentRouteKeys slice19Parent04 Slice19Routes).contains
        (candidateKey slice19Parent04 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent04 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent04_pin01_coverage

theorem slice19Parent04_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent04 2).all (fun inserted =>
      (parentRouteKeys slice19Parent04 Slice19Routes).contains
        (candidateKey slice19Parent04 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent04 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent04_pin02_coverage

theorem slice19Parent04_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent04 3).all (fun inserted =>
      (parentRouteKeys slice19Parent04 Slice19Routes).contains
        (candidateKey slice19Parent04 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent04 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent04_pin03_coverage

theorem slice19Parent04_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent04 4).all (fun inserted =>
      (parentRouteKeys slice19Parent04 Slice19Routes).contains
        (candidateKey slice19Parent04 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent04 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent04_pin04_coverage

theorem slice19Parent04_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent04 5).all (fun inserted =>
      (parentRouteKeys slice19Parent04 Slice19Routes).contains
        (candidateKey slice19Parent04 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent04 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent04_pin05_coverage

theorem slice19Parent04_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent04 6).all (fun inserted =>
      (parentRouteKeys slice19Parent04 Slice19Routes).contains
        (candidateKey slice19Parent04 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent04 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent04_pin06_coverage

theorem slice19Parent04_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent04 7).all (fun inserted =>
      (parentRouteKeys slice19Parent04 Slice19Routes).contains
        (candidateKey slice19Parent04 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent04 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent04_pin07_coverage

theorem slice19Parent04_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent04 8).all (fun inserted =>
      (parentRouteKeys slice19Parent04 Slice19Routes).contains
        (candidateKey slice19Parent04 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent04 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent04_pin08_coverage

theorem slice19Parent04_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent04 9).all (fun inserted =>
      (parentRouteKeys slice19Parent04 Slice19Routes).contains
        (candidateKey slice19Parent04 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent04 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent04_pin09_coverage

theorem slice19Parent04_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent04 10).all (fun inserted =>
      (parentRouteKeys slice19Parent04 Slice19Routes).contains
        (candidateKey slice19Parent04 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent04 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent04_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
