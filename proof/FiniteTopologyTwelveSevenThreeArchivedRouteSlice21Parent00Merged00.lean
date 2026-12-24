module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice21
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice21Parent00 : Rows := [2032, 2032, 1840, 1984, 0, 0, 0, 0, 0, 0, 0]

theorem slice21Parent00_original_address : Slice21Parents[0]? = some slice21Parent00 := rfl

#print axioms slice21Parent00_original_address

theorem slice21Parent00_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent00 0).all (fun inserted =>
      (parentRouteKeys slice21Parent00 Slice21Routes).contains
        (candidateKey slice21Parent00 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent00 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent00_pin00_coverage

theorem slice21Parent00_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent00 1).all (fun inserted =>
      (parentRouteKeys slice21Parent00 Slice21Routes).contains
        (candidateKey slice21Parent00 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent00 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent00_pin01_coverage

theorem slice21Parent00_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent00 2).all (fun inserted =>
      (parentRouteKeys slice21Parent00 Slice21Routes).contains
        (candidateKey slice21Parent00 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent00 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent00_pin02_coverage

theorem slice21Parent00_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent00 3).all (fun inserted =>
      (parentRouteKeys slice21Parent00 Slice21Routes).contains
        (candidateKey slice21Parent00 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent00 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent00_pin03_coverage

theorem slice21Parent00_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent00 4).all (fun inserted =>
      (parentRouteKeys slice21Parent00 Slice21Routes).contains
        (candidateKey slice21Parent00 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent00 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent00_pin04_coverage

theorem slice21Parent00_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent00 5).all (fun inserted =>
      (parentRouteKeys slice21Parent00 Slice21Routes).contains
        (candidateKey slice21Parent00 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent00 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent00_pin05_coverage

theorem slice21Parent00_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice21Parent00 6).all (fun inserted =>
      (parentRouteKeys slice21Parent00 Slice21Routes).contains
        (candidateKey slice21Parent00 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice21Parent00 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice21Parent00_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
