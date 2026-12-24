module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent06Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent06Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent06Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent06Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent06Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent06Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent06Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent06_coverage :
    checkRegrowthRoster [slice09Parent06] Slice09Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice09Parent06 Slice09Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice09Parent06_pin00_coverage, slice09Parent06_pin01_coverage, slice09Parent06_pin02_coverage, slice09Parent06_pin03_coverage, slice09Parent06_pin04_coverage, slice09Parent06_pin05_coverage, slice09Parent06_pin06_coverage, slice09Parent06_pin07_coverage, slice09Parent06_pin08_coverage, slice09Parent06_pin09_coverage, slice09Parent06_pin10_coverage, Bool.true_and]

#print axioms slice09Parent06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
