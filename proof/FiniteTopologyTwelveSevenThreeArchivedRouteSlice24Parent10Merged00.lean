module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice24
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice24Parent10 : Rows := [2016, 2040, 2041, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice24Parent10_original_address : Slice24Parents[10]? = some slice24Parent10 := rfl

#print axioms slice24Parent10_original_address

theorem slice24Parent10_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent10 0).all (fun inserted =>
      (parentRouteKeys slice24Parent10 Slice24Routes).contains
        (candidateKey slice24Parent10 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent10 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent10_pin00_coverage

theorem slice24Parent10_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent10 1).all (fun inserted =>
      (parentRouteKeys slice24Parent10 Slice24Routes).contains
        (candidateKey slice24Parent10 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent10 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent10_pin01_coverage

theorem slice24Parent10_pin02_at0000 :
    checkPinWindow slice24Parent10 Slice24Routes 2 0 32 = true := by
  decide +kernel

#print axioms slice24Parent10_pin02_at0000

theorem slice24Parent10_pin02_at0032 :
    checkPinWindow slice24Parent10 Slice24Routes 2 32 32 = true := by
  decide +kernel

#print axioms slice24Parent10_pin02_at0032

theorem slice24Parent10_pin02_at0064 :
    checkPinWindow slice24Parent10 Slice24Routes 2 64 32 = true := by
  decide +kernel

#print axioms slice24Parent10_pin02_at0064

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
