module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent15Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent15Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent15Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent15Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent15Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent15Pin07
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent15Pin08
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent15Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent15Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice13Parent15_coverage :
    checkRegrowthRoster [slice13Parent15] Slice13Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice13Parent15 Slice13Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice13Parent15_pin00_coverage, slice13Parent15_pin01_coverage, slice13Parent15_pin02_coverage, slice13Parent15_pin03_coverage, slice13Parent15_pin04_coverage, slice13Parent15_pin05_coverage, slice13Parent15_pin06_coverage, slice13Parent15_pin07_coverage, slice13Parent15_pin08_coverage, slice13Parent15_pin09_coverage, slice13Parent15_pin10_coverage, Bool.true_and]

#print axioms slice13Parent15_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
