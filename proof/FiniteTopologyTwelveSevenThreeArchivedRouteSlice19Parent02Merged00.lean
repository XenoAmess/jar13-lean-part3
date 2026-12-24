module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice19Parent02 : Rows := [2032, 2016, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice19Parent02_original_address : Slice19Parents[2]? = some slice19Parent02 := rfl

#print axioms slice19Parent02_original_address

theorem slice19Parent02_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent02 0).all (fun inserted =>
      (parentRouteKeys slice19Parent02 Slice19Routes).contains
        (candidateKey slice19Parent02 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent02 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent02_pin00_coverage

theorem slice19Parent02_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent02 1).all (fun inserted =>
      (parentRouteKeys slice19Parent02 Slice19Routes).contains
        (candidateKey slice19Parent02 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent02 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent02_pin01_coverage

theorem slice19Parent02_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent02 2).all (fun inserted =>
      (parentRouteKeys slice19Parent02 Slice19Routes).contains
        (candidateKey slice19Parent02 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent02 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent02_pin02_coverage

theorem slice19Parent02_pin03_at0000 :
    checkPinWindow slice19Parent02 Slice19Routes 3 0 32 = true := by
  decide +kernel

#print axioms slice19Parent02_pin03_at0000

theorem slice19Parent02_pin03_at0032 :
    checkPinWindow slice19Parent02 Slice19Routes 3 32 32 = true := by
  decide +kernel

#print axioms slice19Parent02_pin03_at0032

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
