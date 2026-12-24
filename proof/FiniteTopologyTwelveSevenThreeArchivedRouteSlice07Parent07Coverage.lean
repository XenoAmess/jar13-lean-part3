module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent07Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent07Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent07Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent07Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent07Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent07Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent07Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent07_coverage :
    checkRegrowthRoster [slice07Parent07] Slice07Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice07Parent07 Slice07Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice07Parent07_pin00_coverage, slice07Parent07_pin01_coverage, slice07Parent07_pin02_coverage, slice07Parent07_pin03_coverage, slice07Parent07_pin04_coverage, slice07Parent07_pin05_coverage, slice07Parent07_pin06_coverage, slice07Parent07_pin07_coverage, slice07Parent07_pin08_coverage, slice07Parent07_pin09_coverage, slice07Parent07_pin10_coverage, Bool.true_and]

#print axioms slice07Parent07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
