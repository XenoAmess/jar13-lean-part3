module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice24
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice24Parent12 : Rows := [2024, 2032, 2041, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice24Parent12_original_address : Slice24Parents[12]? = some slice24Parent12 := rfl

#print axioms slice24Parent12_original_address

theorem slice24Parent12_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent12 0).all (fun inserted =>
      (parentRouteKeys slice24Parent12 Slice24Routes).contains
        (candidateKey slice24Parent12 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent12 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent12_pin00_coverage

theorem slice24Parent12_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice24Parent12 1).all (fun inserted =>
      (parentRouteKeys slice24Parent12 Slice24Routes).contains
        (candidateKey slice24Parent12 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice24Parent12 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice24Parent12_pin01_coverage

theorem slice24Parent12_pin02_at0000 :
    checkPinWindow slice24Parent12 Slice24Routes 2 0 32 = true := by
  decide +kernel

#print axioms slice24Parent12_pin02_at0000

theorem slice24Parent12_pin02_at0032 :
    checkPinWindow slice24Parent12 Slice24Routes 2 32 32 = true := by
  decide +kernel

#print axioms slice24Parent12_pin02_at0032

theorem slice24Parent12_pin02_at0064 :
    checkPinWindow slice24Parent12 Slice24Routes 2 64 32 = true := by
  decide +kernel

#print axioms slice24Parent12_pin02_at0064

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
