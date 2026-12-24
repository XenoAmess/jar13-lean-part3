module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice24
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice24Parent09 : Rows := [2016, 2040, 2033, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice24Parent09_original_address : Slice24Parents[9]? = some slice24Parent09 := rfl

#print axioms slice24Parent09_original_address

theorem slice24Parent09_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent09 0).all (fun inserted =>
      (parentRouteKeys slice24Parent09 Slice24Routes).contains
        (candidateKey slice24Parent09 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent09 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent09_pin00_coverage

theorem slice24Parent09_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent09 1).all (fun inserted =>
      (parentRouteKeys slice24Parent09 Slice24Routes).contains
        (candidateKey slice24Parent09 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent09 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent09_pin01_coverage

theorem slice24Parent09_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent09 2).all (fun inserted =>
      (parentRouteKeys slice24Parent09 Slice24Routes).contains
        (candidateKey slice24Parent09 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent09 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent09_pin02_coverage

theorem slice24Parent09_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent09 3).all (fun inserted =>
      (parentRouteKeys slice24Parent09 Slice24Routes).contains
        (candidateKey slice24Parent09 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent09 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent09_pin03_coverage

theorem slice24Parent09_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent09 4).all (fun inserted =>
      (parentRouteKeys slice24Parent09 Slice24Routes).contains
        (candidateKey slice24Parent09 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent09 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent09_pin04_coverage

theorem slice24Parent09_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent09 5).all (fun inserted =>
      (parentRouteKeys slice24Parent09 Slice24Routes).contains
        (candidateKey slice24Parent09 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent09 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent09_pin05_coverage

theorem slice24Parent09_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent09 6).all (fun inserted =>
      (parentRouteKeys slice24Parent09 Slice24Routes).contains
        (candidateKey slice24Parent09 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent09 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent09_pin06_coverage

theorem slice24Parent09_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent09 7).all (fun inserted =>
      (parentRouteKeys slice24Parent09 Slice24Routes).contains
        (candidateKey slice24Parent09 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent09 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent09_pin07_coverage

theorem slice24Parent09_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent09 8).all (fun inserted =>
      (parentRouteKeys slice24Parent09 Slice24Routes).contains
        (candidateKey slice24Parent09 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent09 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent09_pin08_coverage

theorem slice24Parent09_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent09 9).all (fun inserted =>
      (parentRouteKeys slice24Parent09 Slice24Routes).contains
        (candidateKey slice24Parent09 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent09 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent09_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
