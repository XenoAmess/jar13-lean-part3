module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent15Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent15Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent15Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent15Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent15Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent15Pin07
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent15Pin08
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent15Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent15Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice14Parent15_coverage :
    checkRegrowthRoster [slice14Parent15] Slice14Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice14Parent15 Slice14Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice14Parent15_pin00_coverage, slice14Parent15_pin01_coverage, slice14Parent15_pin02_coverage, slice14Parent15_pin03_coverage, slice14Parent15_pin04_coverage, slice14Parent15_pin05_coverage, slice14Parent15_pin06_coverage, slice14Parent15_pin07_coverage, slice14Parent15_pin08_coverage, slice14Parent15_pin09_coverage, slice14Parent15_pin10_coverage, Bool.true_and]

#print axioms slice14Parent15_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
