module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent02Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent02Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent02Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent02Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent02Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent02Pin07
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent02Pin08
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent02Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent02Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice14Parent02_coverage :
    checkRegrowthRoster [slice14Parent02] Slice14Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice14Parent02 Slice14Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice14Parent02_pin00_coverage, slice14Parent02_pin01_coverage, slice14Parent02_pin02_coverage, slice14Parent02_pin03_coverage, slice14Parent02_pin04_coverage, slice14Parent02_pin05_coverage, slice14Parent02_pin06_coverage, slice14Parent02_pin07_coverage, slice14Parent02_pin08_coverage, slice14Parent02_pin09_coverage, slice14Parent02_pin10_coverage, Bool.true_and]

#print axioms slice14Parent02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
