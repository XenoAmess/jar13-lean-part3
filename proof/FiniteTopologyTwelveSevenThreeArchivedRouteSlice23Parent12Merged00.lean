module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice23
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice23Parent12 : Rows := [1792, 2032, 2041, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice23Parent12_original_address : Slice23Parents[12]? = some slice23Parent12 := rfl

#print axioms slice23Parent12_original_address

theorem slice23Parent12_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent12 0).all (fun inserted =>
      (parentRouteKeys slice23Parent12 Slice23Routes).contains
        (candidateKey slice23Parent12 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent12 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent12_pin00_coverage

theorem slice23Parent12_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent12 1).all (fun inserted =>
      (parentRouteKeys slice23Parent12 Slice23Routes).contains
        (candidateKey slice23Parent12 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent12 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent12_pin01_coverage

theorem slice23Parent12_pin02_at0000 :
    checkPinWindow slice23Parent12 Slice23Routes 2 0 32 = true := by
  decide +kernel

#print axioms slice23Parent12_pin02_at0000

theorem slice23Parent12_pin02_at0032 :
    checkPinWindow slice23Parent12 Slice23Routes 2 32 32 = true := by
  decide +kernel

#print axioms slice23Parent12_pin02_at0032

theorem slice23Parent12_pin02_at0064 :
    checkPinWindow slice23Parent12 Slice23Routes 2 64 32 = true := by
  decide +kernel

#print axioms slice23Parent12_pin02_at0064

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
