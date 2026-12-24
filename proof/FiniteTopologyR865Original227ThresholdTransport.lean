module

public import FiniteTopologyR865Original227IndexedFirstWindow

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open WeakDeletionMaskedBeat R490FloorChecks

theorem original227_two_early_layouts_checked :
    (original227OrderedRows.take 2).all originalLayoutCheck227 = true := by
  decide +kernel

private theorem branchFloorCheckFast_weakens {n low high : Nat} {r : Rows}
    (bound : low ≤ high) (good : branchFloorCheckFast n high r = true) :
    branchFloorCheckFast n low r = true := by
  simp only [branchFloorCheckFast, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at good ⊢
  obtain ⟨root, listed, minimal, other, found, different, count⟩ := good
  exact ⟨root, listed, minimal, other, found, different, bound.trans count⟩

private theorem markFloorOnOriginalTwoBeatIndex_weakens {n low high : Nat} {r : Rows}
    {up down : Vector Nat (n+1)} {x : Fin (n+1)} (bound : low ≤ high)
    (good : markFloorOnOriginalTwoBeatIndex n high r up down x = true) :
    markFloorOnOriginalTwoBeatIndex n low r up down x = true := by
  unfold markFloorOnOriginalTwoBeatIndex at good ⊢
  split at good
  · rename_i skip
    simp only [if_pos skip]
  · rename_i check
    simp only [if_neg check]
    rw [Bool.or_eq_true] at good ⊢
    rcases good with direct | compressed
    · exact Or.inl (branchFloorCheckFast_weakens bound direct)
    · apply Or.inr
      dsimp only at compressed ⊢
      rw [Bool.or_eq_true] at compressed ⊢
      rcases compressed with floor | known
      · exact Or.inl (branchFloorCheckFast_weakens bound floor)
      · exact Or.inr known

private theorem if_floor_weakens {c : Prop} [Decidable c] {low high : Bool}
    (step : high = true → low = true) (good : (if c then high else true) = true) :
    (if c then low else true) = true := by
  split at good
  · rename_i selected
    exact (if_pos selected).trans (step good)
  · rename_i skipped
    exact if_neg skipped

private theorem attachmentPairCheckIndexedPrefiltered_weakens {n low high : Nat}
    {middle : Rows} {lower : Vector Nat (n+1)} {p : Fin n} {midWeak : Bool}
    {second : Fin (n+1) × DownUpDescriptor} (bound : low ≤ high)
    (good : attachmentPairCheckIndexedPrefiltered n high middle lower p midWeak second = true) :
    attachmentPairCheckIndexedPrefiltered n low middle lower p midWeak second = true := by
  unfold attachmentPairCheckIndexedPrefiltered at good ⊢
  dsimp only at good ⊢
  split at good
  · rename_i selected
    simp only [if_pos selected]
    simp only [Bool.and_eq_true] at good ⊢
    obtain ⟨first, later⟩ := good
    exact ⟨if_floor_weakens (markFloorOnOriginalTwoBeatIndex_weakens bound) first,
      if_floor_weakens (markFloorOnOriginalTwoBeatIndex_weakens bound) later⟩
  · rename_i skipped
    exact if_neg skipped

def original227FirstCheckAt (q : Nat) (r : Rows) (first : Fin 11 × DownUpDescriptor) : Bool :=
  let middle := appendDownUp 11 r first.2
  let lower := lowerMasks 12 middle
  let weak := maskedWeak (upperMasks 12 middle) lower first.1.castSucc
  (cachedBeatAttachments 12 middle).all
    (attachmentPairCheckIndexedPrefiltered 11 q middle lower first.1 weak)

def original227FirstWindowAt (q row start count : Nat) : Bool :=
  let r := original227OrderedRows.getD row []
  (((cachedBeatAttachments 11 r).drop start).take count).all (original227FirstCheckAt q r)

theorem original227_floor3_window_of_floor4 {row start count : Nat}
    (good : original227IndexedFirstWindow row start count = true) :
    original227FirstWindowAt 3 row start count = true := by
  apply List.all_eq_true.mpr
  intro first listed
  change original227FirstCheckAt 3 (original227OrderedRows.getD row []) first = true
  apply List.all_eq_true.mpr
  intro second included
  have firstOK := List.all_eq_true.mp good first listed
  have secondOK := List.all_eq_true.mp firstOK second included
  exact attachmentPairCheckIndexedPrefiltered_weakens (by decide : 3 ≤ 4) secondOK

#print axioms original227_two_early_layouts_checked
#print axioms original227_floor3_window_of_floor4

end FiniteTopology.WeakDeletionAddSixTwoBeat
