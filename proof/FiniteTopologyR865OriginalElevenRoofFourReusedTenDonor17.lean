module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed032_080Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor17

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r193 : Route := ⟨[1920, 1408, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 55, 63, 63],[9, 10, 8, 7, 5, 6, 0, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r193_denies (order : StrictOrder 11 r193.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r193 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_080.denies_at_legacy_labels) order

def r194 : Route := ⟨[1920, 384, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 55, 63, 63],[9, 10, 8, 7, 5, 6, 0, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r194_denies (order : StrictOrder 11 r194.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r194 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_080.denies_at_legacy_labels) order

def r195 : Route := ⟨[1664, 1920, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 55, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r195_denies (order : StrictOrder 11 r195.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r195 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_080.denies_at_legacy_labels) order

def r196 : Route := ⟨[1152, 1920, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 55, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r196_denies (order : StrictOrder 11 r196.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r196 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_080.denies_at_legacy_labels) order

def r200 : Route := ⟨[1792, 1920, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 55, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r200_denies (order : StrictOrder 11 r200.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r200 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_080.denies_at_legacy_labels) order

def r201 : Route := ⟨[1280, 1920, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 55, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r201_denies (order : StrictOrder 11 r201.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r201 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_080.denies_at_legacy_labels) order

def r202 : Route := ⟨[1536, 1920, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 55, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r202_denies (order : StrictOrder 11 r202.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r202 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_080.denies_at_legacy_labels) order

def r260 : Route := ⟨[1920, 1984, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 55, 63, 63],[9, 10, 8, 7, 5, 6, 0, 2, 3, 4],[6, 8, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r260_denies (order : StrictOrder 11 r260.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r260 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_080.denies_at_legacy_labels) order

def r261 : Route := ⟨[1920, 1728, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 55, 63, 63],[9, 10, 8, 7, 5, 6, 0, 2, 3, 4],[6, 8, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r261_denies (order : StrictOrder 11 r261.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r261 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_080.denies_at_legacy_labels) order

def r263 : Route := ⟨[1920, 1856, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 55, 63, 63],[9, 10, 8, 7, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r263_denies (order : StrictOrder 11 r263.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r263 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_080.denies_at_legacy_labels) order

def r283 : Route := ⟨[1920, 1760, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 55, 63, 63],[9, 10, 8, 7, 5, 6, 0, 2, 3, 4],[6, 8, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r283_denies (order : StrictOrder 11 r283.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r283 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_080.denies_at_legacy_labels) order

def r284 : Route := ⟨[1920, 1888, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 55, 63, 63],[9, 10, 8, 7, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r284_denies (order : StrictOrder 11 r284.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r284 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_080.denies_at_legacy_labels) order

def r285 : Route := ⟨[1920, 1632, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 55, 63, 63],[9, 10, 8, 7, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r285_denies (order : StrictOrder 11 r285.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r285 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_080.denies_at_legacy_labels) order

#print axioms r193_denies
#print axioms r194_denies
#print axioms r195_denies
#print axioms r196_denies
#print axioms r200_denies
#print axioms r201_denies
#print axioms r202_denies
#print axioms r260_denies
#print axioms r261_denies
#print axioms r263_denies
#print axioms r283_denies
#print axioms r284_denies
#print axioms r285_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor17
