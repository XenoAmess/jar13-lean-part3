module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent16Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent16Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent16Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent16Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent16Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent16Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent16Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice16Parent16_coverage :
    checkRegrowthRoster [slice16Parent16] Slice16Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice16Parent16 Slice16Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice16Parent16_pin00_coverage, slice16Parent16_pin01_coverage, slice16Parent16_pin02_coverage, slice16Parent16_pin03_coverage, slice16Parent16_pin04_coverage, slice16Parent16_pin05_coverage, slice16Parent16_pin06_coverage, slice16Parent16_pin07_coverage, slice16Parent16_pin08_coverage, slice16Parent16_pin09_coverage, slice16Parent16_pin10_coverage, Bool.true_and]

#print axioms slice16Parent16_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
