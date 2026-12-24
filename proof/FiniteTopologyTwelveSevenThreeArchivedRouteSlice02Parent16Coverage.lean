module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent16Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent16Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent16Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent16Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent16Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent16Pins070809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent16Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent16_coverage :
    checkRegrowthRoster [slice02Parent16] Slice02Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice02Parent16 Slice02Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice02Parent16_pin00_coverage, slice02Parent16_pin01_coverage, slice02Parent16_pin02_coverage, slice02Parent16_pin03_coverage, slice02Parent16_pin04_coverage, slice02Parent16_pin05_coverage, slice02Parent16_pin06_coverage, slice02Parent16_pin07_coverage, slice02Parent16_pin08_coverage, slice02Parent16_pin09_coverage, slice02Parent16_pin10_coverage, Bool.true_and]

#print axioms slice02Parent16_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
