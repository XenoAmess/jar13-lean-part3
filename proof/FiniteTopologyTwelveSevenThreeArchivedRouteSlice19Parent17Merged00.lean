module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice19Parent17 : Rows := [2032, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice19Parent17_original_address : Slice19Parents[17]? = some slice19Parent17 := rfl

#print axioms slice19Parent17_original_address

theorem slice19Parent17_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent17 0).all (fun inserted =>
      (parentRouteKeys slice19Parent17 Slice19Routes).contains
        (candidateKey slice19Parent17 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent17 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent17_pin00_coverage

theorem slice19Parent17_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent17 1).all (fun inserted =>
      (parentRouteKeys slice19Parent17 Slice19Routes).contains
        (candidateKey slice19Parent17 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent17 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent17_pin01_coverage

theorem slice19Parent17_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent17 2).all (fun inserted =>
      (parentRouteKeys slice19Parent17 Slice19Routes).contains
        (candidateKey slice19Parent17 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent17 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent17_pin02_coverage

theorem slice19Parent17_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent17 3).all (fun inserted =>
      (parentRouteKeys slice19Parent17 Slice19Routes).contains
        (candidateKey slice19Parent17 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent17 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent17_pin03_coverage

theorem slice19Parent17_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent17 4).all (fun inserted =>
      (parentRouteKeys slice19Parent17 Slice19Routes).contains
        (candidateKey slice19Parent17 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent17 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent17_pin04_coverage

theorem slice19Parent17_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent17 5).all (fun inserted =>
      (parentRouteKeys slice19Parent17 Slice19Routes).contains
        (candidateKey slice19Parent17 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent17 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent17_pin05_coverage

theorem slice19Parent17_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent17 6).all (fun inserted =>
      (parentRouteKeys slice19Parent17 Slice19Routes).contains
        (candidateKey slice19Parent17 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent17 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent17_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
