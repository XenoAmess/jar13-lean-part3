module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice23
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice23Parent09 : Rows := [1536, 2041, 2041, 0, 0, 0, 0, 0, 0, 0, 0]

theorem slice23Parent09_original_address : Slice23Parents[9]? = some slice23Parent09 := rfl

#print axioms slice23Parent09_original_address

theorem slice23Parent09_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice23Parent09 0).all (fun inserted =>
      (parentRouteKeys slice23Parent09 Slice23Routes).contains
        (candidateKey slice23Parent09 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice23Parent09 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice23Parent09_pin00_coverage

theorem slice23Parent09_pin01_at0000 :
    checkPinWindow slice23Parent09 Slice23Routes 1 0 32 = true := by
  decide +kernel

#print axioms slice23Parent09_pin01_at0000

theorem slice23Parent09_pin01_at0032 :
    checkPinWindow slice23Parent09 Slice23Routes 1 32 32 = true := by
  decide +kernel

#print axioms slice23Parent09_pin01_at0032

theorem slice23Parent09_pin01_at0064 :
    checkPinWindow slice23Parent09 Slice23Routes 1 64 32 = true := by
  decide +kernel

#print axioms slice23Parent09_pin01_at0064

theorem slice23Parent09_pin01_at0096 :
    checkPinWindow slice23Parent09 Slice23Routes 1 96 32 = true := by
  decide +kernel

#print axioms slice23Parent09_pin01_at0096

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
