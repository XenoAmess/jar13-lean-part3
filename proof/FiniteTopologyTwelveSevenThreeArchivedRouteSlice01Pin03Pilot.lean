module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice01
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice01Parent01 : Rows := [240, 2032, 1792, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice01Parent01_original_address : Slice01Parents[1]? = some slice01Parent01 := rfl

private theorem slice01Parent01_pin03_veto :
    checkRegrowthPinVeto slice01Parent01 Slice01Routes 3 = true := by
  decide +kernel

theorem slice01Parent01_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice01Parent01 3).all (fun inserted =>
      (parentRouteKeys slice01Parent01 Slice01Routes).contains
        (candidateKey slice01Parent01 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice01Parent01 3 inserted)) = true :=
  checkRegrowthPinVeto_sound slice01Parent01_pin03_veto

#print axioms slice01Parent01_original_address
#print axioms slice01Parent01_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
