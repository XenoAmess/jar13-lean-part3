module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent05Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent05Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent05Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent05Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent05Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent05Pin07
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent05Pin08
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent05Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent05Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice16Parent05_coverage :
    checkRegrowthRoster [slice16Parent05] Slice16Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice16Parent05 Slice16Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice16Parent05_pin00_coverage, slice16Parent05_pin01_coverage, slice16Parent05_pin02_coverage, slice16Parent05_pin03_coverage, slice16Parent05_pin04_coverage, slice16Parent05_pin05_coverage, slice16Parent05_pin06_coverage, slice16Parent05_pin07_coverage, slice16Parent05_pin08_coverage, slice16Parent05_pin09_coverage, slice16Parent05_pin10_coverage, Bool.true_and]

#print axioms slice16Parent05_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
