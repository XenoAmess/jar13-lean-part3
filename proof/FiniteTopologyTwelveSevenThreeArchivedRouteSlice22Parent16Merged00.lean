module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice22
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice22Parent16 : Rows := [2032, 2032, 2033, 2037, 0, 0, 0, 0, 0, 0, 0]

theorem slice22Parent16_original_address : Slice22Parents[16]? = some slice22Parent16 := rfl

#print axioms slice22Parent16_original_address

theorem slice22Parent16_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent16 0).all (fun inserted =>
      (parentRouteKeys slice22Parent16 Slice22Routes).contains
        (candidateKey slice22Parent16 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent16 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent16_pin00_coverage

theorem slice22Parent16_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent16 1).all (fun inserted =>
      (parentRouteKeys slice22Parent16 Slice22Routes).contains
        (candidateKey slice22Parent16 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent16 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent16_pin01_coverage

theorem slice22Parent16_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent16 2).all (fun inserted =>
      (parentRouteKeys slice22Parent16 Slice22Routes).contains
        (candidateKey slice22Parent16 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent16 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent16_pin02_coverage

theorem slice22Parent16_pin03_at0000 :
    checkPinWindow slice22Parent16 Slice22Routes 3 0 32 = true := by
  decide +kernel

#print axioms slice22Parent16_pin03_at0000

theorem slice22Parent16_pin03_at0032 :
    checkPinWindow slice22Parent16 Slice22Routes 3 32 32 = true := by
  decide +kernel

#print axioms slice22Parent16_pin03_at0032

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
