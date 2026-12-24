module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent01Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent01Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent01Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent01Pins0304
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent01Pins050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent01Pins080910

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent01_coverage :
    checkRegrowthRoster [slice18Parent01] Slice18Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice18Parent01 Slice18Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice18Parent01_pin00_coverage, slice18Parent01_pin01_coverage, slice18Parent01_pin02_coverage, slice18Parent01_pin03_coverage, slice18Parent01_pin04_coverage, slice18Parent01_pin05_coverage, slice18Parent01_pin06_coverage, slice18Parent01_pin07_coverage, slice18Parent01_pin08_coverage, slice18Parent01_pin09_coverage, slice18Parent01_pin10_coverage, Bool.true_and]

#print axioms slice18Parent01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
