module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent00Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent00Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent00Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent00Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent00Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent00Pins0708
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent00Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent00Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent00_coverage :
    checkRegrowthRoster [slice10Parent00] Slice10Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice10Parent00 Slice10Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice10Parent00_pin00_coverage, slice10Parent00_pin01_coverage, slice10Parent00_pin02_coverage, slice10Parent00_pin03_coverage, slice10Parent00_pin04_coverage, slice10Parent00_pin05_coverage, slice10Parent00_pin06_coverage, slice10Parent00_pin07_coverage, slice10Parent00_pin08_coverage, slice10Parent00_pin09_coverage, slice10Parent00_pin10_coverage, Bool.true_and]

#print axioms slice10Parent00_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
