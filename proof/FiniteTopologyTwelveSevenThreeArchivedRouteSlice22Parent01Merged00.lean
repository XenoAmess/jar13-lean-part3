module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice22
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice22Parent01 : Rows := [2032, 2032, 2016, 1920, 0, 0, 0, 0, 0, 0, 0]

theorem slice22Parent01_original_address : Slice22Parents[1]? = some slice22Parent01 := rfl

#print axioms slice22Parent01_original_address

theorem slice22Parent01_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent01 0).all (fun inserted =>
      (parentRouteKeys slice22Parent01 Slice22Routes).contains
        (candidateKey slice22Parent01 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent01 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent01_pin00_coverage

theorem slice22Parent01_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent01 1).all (fun inserted =>
      (parentRouteKeys slice22Parent01 Slice22Routes).contains
        (candidateKey slice22Parent01 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent01 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent01_pin01_coverage

theorem slice22Parent01_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent01 2).all (fun inserted =>
      (parentRouteKeys slice22Parent01 Slice22Routes).contains
        (candidateKey slice22Parent01 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent01 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent01_pin02_coverage

theorem slice22Parent01_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent01 3).all (fun inserted =>
      (parentRouteKeys slice22Parent01 Slice22Routes).contains
        (candidateKey slice22Parent01 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent01 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent01_pin03_coverage

theorem slice22Parent01_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent01 4).all (fun inserted =>
      (parentRouteKeys slice22Parent01 Slice22Routes).contains
        (candidateKey slice22Parent01 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent01 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent01_pin04_coverage

theorem slice22Parent01_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent01 5).all (fun inserted =>
      (parentRouteKeys slice22Parent01 Slice22Routes).contains
        (candidateKey slice22Parent01 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent01 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent01_pin05_coverage

theorem slice22Parent01_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent01 6).all (fun inserted =>
      (parentRouteKeys slice22Parent01 Slice22Routes).contains
        (candidateKey slice22Parent01 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent01 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent01_pin06_coverage

theorem slice22Parent01_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent01 7).all (fun inserted =>
      (parentRouteKeys slice22Parent01 Slice22Routes).contains
        (candidateKey slice22Parent01 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent01 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent01_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
