module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent13Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent13Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent13Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent13Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent13Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent13Pins0708
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent13Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent13Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent13_coverage :
    checkRegrowthRoster [slice10Parent13] Slice10Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice10Parent13 Slice10Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice10Parent13_pin00_coverage, slice10Parent13_pin01_coverage, slice10Parent13_pin02_coverage, slice10Parent13_pin03_coverage, slice10Parent13_pin04_coverage, slice10Parent13_pin05_coverage, slice10Parent13_pin06_coverage, slice10Parent13_pin07_coverage, slice10Parent13_pin08_coverage, slice10Parent13_pin09_coverage, slice10Parent13_pin10_coverage, Bool.true_and]

#print axioms slice10Parent13_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
