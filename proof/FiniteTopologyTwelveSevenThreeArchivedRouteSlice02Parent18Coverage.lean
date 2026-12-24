module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent18Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent18Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent18Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent18Pins0304
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent18Pins050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent18Pins080910

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent18_coverage :
    checkRegrowthRoster [slice02Parent18] Slice02Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice02Parent18 Slice02Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice02Parent18_pin00_coverage, slice02Parent18_pin01_coverage, slice02Parent18_pin02_coverage, slice02Parent18_pin03_coverage, slice02Parent18_pin04_coverage, slice02Parent18_pin05_coverage, slice02Parent18_pin06_coverage, slice02Parent18_pin07_coverage, slice02Parent18_pin08_coverage, slice02Parent18_pin09_coverage, slice02Parent18_pin10_coverage, Bool.true_and]

#print axioms slice02Parent18_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
