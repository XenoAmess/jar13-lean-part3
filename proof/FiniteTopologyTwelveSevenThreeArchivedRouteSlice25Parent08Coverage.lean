module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice25Parent08Merged00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinAssembly

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice25Parent08_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice25Parent08 10).all (fun inserted =>
      (parentRouteKeys slice25Parent08 Slice25Routes).contains
        (candidateKey slice25Parent08 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice25Parent08 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice25Parent08_pin10_coverage

theorem slice25Parent08_coverage :
    checkRegrowthRoster [slice25Parent08] Slice25Routes = true := by
  apply checkRegrowthRoster_singleton_of_pins
  · decide +kernel
  · change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).all (checkRegrowthPin slice25Parent08 Slice25Routes) = true
    simp only [List.all_cons, List.all_nil, checkRegrowthPin, slice25Parent08_pin00_coverage, slice25Parent08_pin01_coverage, slice25Parent08_pin02_coverage, slice25Parent08_pin03_coverage, slice25Parent08_pin04_coverage, slice25Parent08_pin05_coverage, slice25Parent08_pin06_coverage, slice25Parent08_pin07_coverage, slice25Parent08_pin08_coverage, slice25Parent08_pin09_coverage, slice25Parent08_pin10_coverage, Bool.true_and]

#print axioms slice25Parent08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
