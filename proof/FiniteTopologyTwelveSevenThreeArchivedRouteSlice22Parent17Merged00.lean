module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice22
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice22Parent17 : Rows := [2032, 2032, 2035, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice22Parent17_original_address : Slice22Parents[17]? = some slice22Parent17 := rfl

#print axioms slice22Parent17_original_address

theorem slice22Parent17_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent17 0).all (fun inserted =>
      (parentRouteKeys slice22Parent17 Slice22Routes).contains
        (candidateKey slice22Parent17 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent17 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent17_pin00_coverage

theorem slice22Parent17_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice22Parent17 1).all (fun inserted =>
      (parentRouteKeys slice22Parent17 Slice22Routes).contains
        (candidateKey slice22Parent17 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice22Parent17 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice22Parent17_pin01_coverage

theorem slice22Parent17_pin02_at0000 :
    checkPinWindow slice22Parent17 Slice22Routes 2 0 32 = true := by
  decide +kernel

#print axioms slice22Parent17_pin02_at0000

theorem slice22Parent17_pin02_at0032 :
    checkPinWindow slice22Parent17 Slice22Routes 2 32 32 = true := by
  decide +kernel

#print axioms slice22Parent17_pin02_at0032

theorem slice22Parent17_pin02_at0064 :
    checkPinWindow slice22Parent17 Slice22Routes 2 64 32 = true := by
  decide +kernel

#print axioms slice22Parent17_pin02_at0064

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
