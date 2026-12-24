module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice22
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice22Parent12 : Rows := [2032, 2032, 2032, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice22Parent12_original_address : Slice22Parents[12]? = some slice22Parent12 := rfl

#print axioms slice22Parent12_original_address

theorem slice22Parent12_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent12 0).all (fun inserted =>
      (parentRouteKeys slice22Parent12 Slice22Routes).contains
        (candidateKey slice22Parent12 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent12 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent12_pin00_coverage

theorem slice22Parent12_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent12 1).all (fun inserted =>
      (parentRouteKeys slice22Parent12 Slice22Routes).contains
        (candidateKey slice22Parent12 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent12 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent12_pin01_coverage

theorem slice22Parent12_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent12 2).all (fun inserted =>
      (parentRouteKeys slice22Parent12 Slice22Routes).contains
        (candidateKey slice22Parent12 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent12 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent12_pin02_coverage

theorem slice22Parent12_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent12 3).all (fun inserted =>
      (parentRouteKeys slice22Parent12 Slice22Routes).contains
        (candidateKey slice22Parent12 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent12 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent12_pin03_coverage

theorem slice22Parent12_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent12 4).all (fun inserted =>
      (parentRouteKeys slice22Parent12 Slice22Routes).contains
        (candidateKey slice22Parent12 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent12 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent12_pin04_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
