module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly
public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice23Parent15Merged00

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice23Parent15_coverage :
    checkRegrowthRoster [slice23Parent15] Slice23Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice23Parent15 Slice23Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice23Parent15_pin00_coverage, slice23Parent15_pin01_coverage, slice23Parent15_pin02_coverage, slice23Parent15_pin03_coverage, slice23Parent15_pin04_coverage, slice23Parent15_pin05_coverage, slice23Parent15_pin06_coverage, slice23Parent15_pin07_coverage, slice23Parent15_pin08_coverage, slice23Parent15_pin09_coverage, slice23Parent15_pin10_coverage, Bool.true_and]

#print axioms slice23Parent15_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
