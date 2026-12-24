module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice19Parent00 : Rows := [2032, 1984, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice19Parent00_original_address : Slice19Parents[0]? = some slice19Parent00 := rfl

#print axioms slice19Parent00_original_address

theorem slice19Parent00_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent00 0).all (fun inserted =>
      (parentRouteKeys slice19Parent00 Slice19Routes).contains
        (candidateKey slice19Parent00 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent00 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent00_pin00_coverage

theorem slice19Parent00_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent00 1).all (fun inserted =>
      (parentRouteKeys slice19Parent00 Slice19Routes).contains
        (candidateKey slice19Parent00 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent00 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent00_pin01_coverage

theorem slice19Parent00_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent00 2).all (fun inserted =>
      (parentRouteKeys slice19Parent00 Slice19Routes).contains
        (candidateKey slice19Parent00 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent00 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent00_pin02_coverage

theorem slice19Parent00_pin03_at0000 :
    checkPinWindow slice19Parent00 Slice19Routes 3 0 32 = true := by
  decide +kernel

#print axioms slice19Parent00_pin03_at0000

theorem slice19Parent00_pin03_at0032 :
    checkPinWindow slice19Parent00 Slice19Routes 3 32 32 = true := by
  decide +kernel

#print axioms slice19Parent00_pin03_at0032

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
