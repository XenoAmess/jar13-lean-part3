module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice24
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice24Parent19 : Rows := [2040, 1912, 1920, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice24Parent19_original_address : Slice24Parents[19]? = some slice24Parent19 := rfl

#print axioms slice24Parent19_original_address

theorem slice24Parent19_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent19 0).all (fun inserted =>
      (parentRouteKeys slice24Parent19 Slice24Routes).contains
        (candidateKey slice24Parent19 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent19 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent19_pin00_coverage

theorem slice24Parent19_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent19 1).all (fun inserted =>
      (parentRouteKeys slice24Parent19 Slice24Routes).contains
        (candidateKey slice24Parent19 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent19 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent19_pin01_coverage

theorem slice24Parent19_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent19 2).all (fun inserted =>
      (parentRouteKeys slice24Parent19 Slice24Routes).contains
        (candidateKey slice24Parent19 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent19 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent19_pin02_coverage

theorem slice24Parent19_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent19 3).all (fun inserted =>
      (parentRouteKeys slice24Parent19 Slice24Routes).contains
        (candidateKey slice24Parent19 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent19 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent19_pin03_coverage

theorem slice24Parent19_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent19 4).all (fun inserted =>
      (parentRouteKeys slice24Parent19 Slice24Routes).contains
        (candidateKey slice24Parent19 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent19 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent19_pin04_coverage

theorem slice24Parent19_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent19 5).all (fun inserted =>
      (parentRouteKeys slice24Parent19 Slice24Routes).contains
        (candidateKey slice24Parent19 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent19 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent19_pin05_coverage

theorem slice24Parent19_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent19 6).all (fun inserted =>
      (parentRouteKeys slice24Parent19 Slice24Routes).contains
        (candidateKey slice24Parent19 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent19 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent19_pin06_coverage

theorem slice24Parent19_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent19 7).all (fun inserted =>
      (parentRouteKeys slice24Parent19 Slice24Routes).contains
        (candidateKey slice24Parent19 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent19 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent19_pin07_coverage

theorem slice24Parent19_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent19 8).all (fun inserted =>
      (parentRouteKeys slice24Parent19 Slice24Routes).contains
        (candidateKey slice24Parent19 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent19 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent19_pin08_coverage

theorem slice24Parent19_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent19 9).all (fun inserted =>
      (parentRouteKeys slice24Parent19 Slice24Routes).contains
        (candidateKey slice24Parent19 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent19 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent19_pin09_coverage

theorem slice24Parent19_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent19 10).all (fun inserted =>
      (parentRouteKeys slice24Parent19 Slice24Routes).contains
        (candidateKey slice24Parent19 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent19 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent19_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
