module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice19Parent15Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice19Parent15_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice19Parent15 10).all (fun inserted =>
      (parentRouteKeys slice19Parent15 Slice19Routes).contains
        (candidateKey slice19Parent15 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice19Parent15 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice19Parent15_pin10_coverage

theorem slice19Parent15_coverage :
    checkRegrowthRoster [slice19Parent15] Slice19Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice19Parent15 Slice19Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice19Parent15_pin00_coverage, slice19Parent15_pin01_coverage, slice19Parent15_pin02_coverage, slice19Parent15_pin03_coverage, slice19Parent15_pin04_coverage, slice19Parent15_pin05_coverage, slice19Parent15_pin06_coverage, slice19Parent15_pin07_coverage, slice19Parent15_pin08_coverage, slice19Parent15_pin09_coverage, slice19Parent15_pin10_coverage, Bool.true_and]

#print axioms slice19Parent15_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
