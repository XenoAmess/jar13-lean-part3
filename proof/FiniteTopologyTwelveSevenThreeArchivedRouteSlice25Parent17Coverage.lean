module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice25Parent17Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice25Parent17_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent17 10).all (fun inserted =>
      (parentRouteKeys slice25Parent17 Slice25Routes).contains
        (candidateKey slice25Parent17 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent17 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent17_pin10_coverage

theorem slice25Parent17_coverage :
    checkRegrowthRoster [slice25Parent17] Slice25Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice25Parent17 Slice25Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice25Parent17_pin00_coverage, slice25Parent17_pin01_coverage, slice25Parent17_pin02_coverage, slice25Parent17_pin03_coverage, slice25Parent17_pin04_coverage, slice25Parent17_pin05_coverage, slice25Parent17_pin06_coverage, slice25Parent17_pin07_coverage, slice25Parent17_pin08_coverage, slice25Parent17_pin09_coverage, slice25Parent17_pin10_coverage, Bool.true_and]

#print axioms slice25Parent17_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
