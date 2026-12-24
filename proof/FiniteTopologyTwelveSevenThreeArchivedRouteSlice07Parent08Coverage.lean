module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent08Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent08Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent08Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent08Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent08Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent08Pins0809
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent08Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent08_coverage :
    checkRegrowthRoster [slice07Parent08] Slice07Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice07Parent08 Slice07Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice07Parent08_pin00_coverage, slice07Parent08_pin01_coverage, slice07Parent08_pin02_coverage, slice07Parent08_pin03_coverage, slice07Parent08_pin04_coverage, slice07Parent08_pin05_coverage, slice07Parent08_pin06_coverage, slice07Parent08_pin07_coverage, slice07Parent08_pin08_coverage, slice07Parent08_pin09_coverage, slice07Parent08_pin10_coverage, Bool.true_and]

#print axioms slice07Parent08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
