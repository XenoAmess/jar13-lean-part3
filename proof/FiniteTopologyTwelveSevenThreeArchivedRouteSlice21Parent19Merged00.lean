module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice21
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice21Parent19 : Rows := [2032, 2032, 2016, 1536, 0, 0, 0, 0, 0, 0, 0]

theorem slice21Parent19_original_address : Slice21Parents[19]? = some slice21Parent19 := rfl

#print axioms slice21Parent19_original_address

theorem slice21Parent19_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent19 0).all (fun inserted =>
      (parentRouteKeys slice21Parent19 Slice21Routes).contains
        (candidateKey slice21Parent19 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent19 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent19_pin00_coverage

theorem slice21Parent19_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent19 1).all (fun inserted =>
      (parentRouteKeys slice21Parent19 Slice21Routes).contains
        (candidateKey slice21Parent19 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent19 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent19_pin01_coverage

theorem slice21Parent19_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent19 2).all (fun inserted =>
      (parentRouteKeys slice21Parent19 Slice21Routes).contains
        (candidateKey slice21Parent19 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent19 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent19_pin02_coverage

theorem slice21Parent19_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent19 3).all (fun inserted =>
      (parentRouteKeys slice21Parent19 Slice21Routes).contains
        (candidateKey slice21Parent19 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent19 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent19_pin03_coverage

theorem slice21Parent19_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent19 4).all (fun inserted =>
      (parentRouteKeys slice21Parent19 Slice21Routes).contains
        (candidateKey slice21Parent19 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent19 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent19_pin04_coverage

theorem slice21Parent19_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent19 5).all (fun inserted =>
      (parentRouteKeys slice21Parent19 Slice21Routes).contains
        (candidateKey slice21Parent19 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent19 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent19_pin05_coverage

theorem slice21Parent19_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent19 6).all (fun inserted =>
      (parentRouteKeys slice21Parent19 Slice21Routes).contains
        (candidateKey slice21Parent19 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent19 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent19_pin06_coverage

theorem slice21Parent19_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent19 7).all (fun inserted =>
      (parentRouteKeys slice21Parent19 Slice21Routes).contains
        (candidateKey slice21Parent19 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent19 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent19_pin07_coverage

theorem slice21Parent19_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent19 8).all (fun inserted =>
      (parentRouteKeys slice21Parent19 Slice21Routes).contains
        (candidateKey slice21Parent19 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent19 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent19_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
