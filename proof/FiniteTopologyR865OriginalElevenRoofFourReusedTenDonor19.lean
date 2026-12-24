module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed028_043Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor19

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r165 : Route := ⟨[1920, 1920, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 63, 63, 63],[8, 9, 10, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r165_denies (order : StrictOrder 11 r165.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r165 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_043.denies_at_legacy_labels) order

def r166 : Route := ⟨[1664, 1920, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 63, 63, 63],[8, 9, 10, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r166_denies (order : StrictOrder 11 r166.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r166 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_043.denies_at_legacy_labels) order

def r167 : Route := ⟨[1152, 1920, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 63, 63, 63],[8, 9, 10, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r167_denies (order : StrictOrder 11 r167.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r167 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_043.denies_at_legacy_labels) order

def r174 : Route := ⟨[1792, 1920, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 63, 63, 63],[8, 9, 10, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r174_denies (order : StrictOrder 11 r174.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r174 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_043.denies_at_legacy_labels) order

def r175 : Route := ⟨[1536, 1920, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 63, 63, 63],[8, 9, 10, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r175_denies (order : StrictOrder 11 r175.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r175 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_043.denies_at_legacy_labels) order

def r251 : Route := ⟨[1920, 1984, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 63, 63, 63],[8, 9, 10, 7, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r251_denies (order : StrictOrder 11 r251.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r251 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_043.denies_at_legacy_labels) order

def r264 : Route := ⟨[1920, 2016, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 63, 63, 63],[8, 9, 10, 7, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r264_denies (order : StrictOrder 11 r264.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r264 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_043.denies_at_legacy_labels) order

def r271 : Route := ⟨[1920, 1888, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 63, 63, 63],[8, 9, 10, 7, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r271_denies (order : StrictOrder 11 r271.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r271 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_043.denies_at_legacy_labels) order

def r288 : Route := ⟨[1920, 2016, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 63, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 0, 1, 2]⟩

theorem r288_denies (order : StrictOrder 11 r288.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r288 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_043.denies_at_legacy_labels) order

def r289 : Route := ⟨[1920, 2016, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 63, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 0, 1, 2]⟩

theorem r289_denies (order : StrictOrder 11 r289.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r289 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_043.denies_at_legacy_labels) order

#print axioms r165_denies
#print axioms r166_denies
#print axioms r167_denies
#print axioms r174_denies
#print axioms r175_denies
#print axioms r251_denies
#print axioms r264_denies
#print axioms r271_denies
#print axioms r288_denies
#print axioms r289_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor19
