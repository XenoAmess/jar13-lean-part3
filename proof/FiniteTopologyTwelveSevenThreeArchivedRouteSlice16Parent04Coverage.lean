module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent04Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent04Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent04Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent04Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent04Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent04Pin07
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent04Pin08
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent04Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent04Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice16Parent04_coverage :
    checkRegrowthRoster [slice16Parent04] Slice16Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice16Parent04 Slice16Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice16Parent04_pin00_coverage, slice16Parent04_pin01_coverage, slice16Parent04_pin02_coverage, slice16Parent04_pin03_coverage, slice16Parent04_pin04_coverage, slice16Parent04_pin05_coverage, slice16Parent04_pin06_coverage, slice16Parent04_pin07_coverage, slice16Parent04_pin08_coverage, slice16Parent04_pin09_coverage, slice16Parent04_pin10_coverage, Bool.true_and]

#print axioms slice16Parent04_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
