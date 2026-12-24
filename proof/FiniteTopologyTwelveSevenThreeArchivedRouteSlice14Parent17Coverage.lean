module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent17Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent17Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent17Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent17Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent17Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent17Pin07
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent17Pin08
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent17Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent17Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice14Parent17_coverage :
    checkRegrowthRoster [slice14Parent17] Slice14Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice14Parent17 Slice14Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice14Parent17_pin00_coverage, slice14Parent17_pin01_coverage, slice14Parent17_pin02_coverage, slice14Parent17_pin03_coverage, slice14Parent17_pin04_coverage, slice14Parent17_pin05_coverage, slice14Parent17_pin06_coverage, slice14Parent17_pin07_coverage, slice14Parent17_pin08_coverage, slice14Parent17_pin09_coverage, slice14Parent17_pin10_coverage, Bool.true_and]

#print axioms slice14Parent17_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
