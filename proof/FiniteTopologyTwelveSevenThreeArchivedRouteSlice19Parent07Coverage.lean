module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice19Parent07Merged00

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice19Parent07_coverage :
    checkRegrowthRoster [slice19Parent07] Slice19Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice19Parent07 Slice19Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice19Parent07_pin00_coverage, slice19Parent07_pin01_coverage, slice19Parent07_pin02_coverage, slice19Parent07_pin03_coverage, slice19Parent07_pin04_coverage, slice19Parent07_pin05_coverage, slice19Parent07_pin06_coverage, slice19Parent07_pin07_coverage, slice19Parent07_pin08_coverage, slice19Parent07_pin09_coverage, slice19Parent07_pin10_coverage, Bool.true_and]

#print axioms slice19Parent07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
