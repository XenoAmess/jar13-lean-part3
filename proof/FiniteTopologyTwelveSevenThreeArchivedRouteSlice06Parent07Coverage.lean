module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent07Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent07Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent07Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent07Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent07Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent07Pins070809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent07Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent07_coverage :
    checkRegrowthRoster [slice06Parent07] Slice06Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice06Parent07 Slice06Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice06Parent07_pin00_coverage, slice06Parent07_pin01_coverage, slice06Parent07_pin02_coverage, slice06Parent07_pin03_coverage, slice06Parent07_pin04_coverage, slice06Parent07_pin05_coverage, slice06Parent07_pin06_coverage, slice06Parent07_pin07_coverage, slice06Parent07_pin08_coverage, slice06Parent07_pin09_coverage, slice06Parent07_pin10_coverage, Bool.true_and]

#print axioms slice06Parent07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
