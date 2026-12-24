module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent05Pin00
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent05Pin01
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent05Pin02
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent05Pin03
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent05Pins04050607
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent05Pin08
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent05Pin09
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent05Pin10

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice12Parent05_coverage :
    checkRegrowthRoster [slice12Parent05] Slice12Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice12Parent05 Slice12Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice12Parent05_pin00_coverage, slice12Parent05_pin01_coverage, slice12Parent05_pin02_coverage, slice12Parent05_pin03_coverage, slice12Parent05_pin04_coverage, slice12Parent05_pin05_coverage, slice12Parent05_pin06_coverage, slice12Parent05_pin07_coverage, slice12Parent05_pin08_coverage, slice12Parent05_pin09_coverage, slice12Parent05_pin10_coverage, Bool.true_and]

#print axioms slice12Parent05_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
