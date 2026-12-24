module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent16Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent16Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent16Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent16Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent16Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent16Pin07
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent16Pin08
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent16Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent16Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice13Parent16_coverage :
    checkRegrowthRoster [slice13Parent16] Slice13Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice13Parent16 Slice13Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice13Parent16_pin00_coverage, slice13Parent16_pin01_coverage, slice13Parent16_pin02_coverage, slice13Parent16_pin03_coverage, slice13Parent16_pin04_coverage, slice13Parent16_pin05_coverage, slice13Parent16_pin06_coverage, slice13Parent16_pin07_coverage, slice13Parent16_pin08_coverage, slice13Parent16_pin09_coverage, slice13Parent16_pin10_coverage, Bool.true_and]

#print axioms slice13Parent16_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
