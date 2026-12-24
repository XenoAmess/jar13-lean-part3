module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent08Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent08Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent08Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent08Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent08Pins040506
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent08Pins0708
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent08Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent08Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice12Parent08_coverage :
    checkRegrowthRoster [slice12Parent08] Slice12Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice12Parent08 Slice12Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice12Parent08_pin00_coverage, slice12Parent08_pin01_coverage, slice12Parent08_pin02_coverage, slice12Parent08_pin03_coverage, slice12Parent08_pin04_coverage, slice12Parent08_pin05_coverage, slice12Parent08_pin06_coverage, slice12Parent08_pin07_coverage, slice12Parent08_pin08_coverage, slice12Parent08_pin09_coverage, slice12Parent08_pin10_coverage, Bool.true_and]

#print axioms slice12Parent08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
