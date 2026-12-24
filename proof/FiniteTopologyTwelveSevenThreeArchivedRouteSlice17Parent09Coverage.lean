module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent09Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent09Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent09Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent09Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent09Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent09Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent09Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice17Parent09_coverage :
    checkRegrowthRoster [slice17Parent09] Slice17Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice17Parent09 Slice17Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice17Parent09_pin00_coverage, slice17Parent09_pin01_coverage, slice17Parent09_pin02_coverage, slice17Parent09_pin03_coverage, slice17Parent09_pin04_coverage, slice17Parent09_pin05_coverage, slice17Parent09_pin06_coverage, slice17Parent09_pin07_coverage, slice17Parent09_pin08_coverage, slice17Parent09_pin09_coverage, slice17Parent09_pin10_coverage, Bool.true_and]

#print axioms slice17Parent09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
