module

public import FiniteTopologyR865OrdinaryEightObservedDepthAssembly
public import ThirteenNoBeatFilteredTables
public import ThirteenOneBeatCoreShape

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open Set Topology ContinuousMap ObstructionStructure
open WeakDeletionDepthOutcome WeakTwoThirteenEightDepthBanks
open ThirteenNoBeatLayout (ordinary_weak_noBeat_level_counts_add_five)
open ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 30000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

theorem noBeatNegativeSized : (keys sourceRelabel0).all (fun row => row.length == 13) = true := by
  decide +kernel

theorem shallow_source_noBeat_target_depth_le_one
    {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (size : Nat.card P = 13) (x : P) (point : IsWeakPoint x)
    (connected : ∀ y, (comparabilitySetoid P).r y x) (core : NoBeat P)
    {b j : Nat} (before : OrderCategoryDepthAt P 2 2 8 1)
    (after : OrderCategoryDepthAt {y : P // y ≠ x} 2 2 b j) : j ≤ 1 := by
  classical
  haveI : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨_,_,maxs,_⟩ := ordinary_weak_noBeat_level_counts_add_five core x connected size.le before.1 point
  obtain ⟨a,b',top,marks,shape,inTable,ord,iso,_,_,_⟩ :=
    ThirteenNoBeatLayout.observed_actual_source size core x point connected before.1
  let r := ThirteenNoBeatLayout.orderedRows a b' top
  have raised : observedNoBeatCheck r = true :=
    List.all_eq_true.mp (all_observed_no_beat_depth_checked a b' shape) (top,marks) inTable
  have invalid := not_gate ord ((noBeat_orderIso_iff iso).mpr core)
    (count_of_iso ord iso maxs) (before.1.of_homeomorph (lowerSetHomeomorph iso))
  have outer : (rootGate 13 r = true ∨ (keys sourceRelabel0).contains r = true) ∨
      allMarkedGraphOrCover 13 (keys targetRelabel0) r = true := by
    simpa only [observedNoBeatCheck, Bool.or_eq_true] using raised
  have resolved : (keys sourceRelabel0).contains r = true ∨
      allMarkedGraphOrCover 13 (keys targetRelabel0) r = true := by
    rcases outer with (gated | obstruction) | checked
    · cases invalid.symm.trans gated
    · exact Or.inl obstruction
    · exact Or.inr checked
  rcases resolved with obstruction | checked
  · have listed := List.contains_iff_mem.mp obstruction
    have rowSize : r.length = 13 := beq_iff_eq.mp (List.all_eq_true.mp noBeatNegativeSized r listed)
    have first := (source_has_first before).of_homeomorph
      (lowerSetHomeomorph (iteratedSubdivision_congr iso 1))
    exact (source_bank_0 ord rowSize listed first).elim
  · exact depth_le_one_of_labelled_marked_scan ord iso checked target_bank_0 x point
      (fun h => h.elim (core x).1 (core x).2) connected before after

#print axioms shallow_source_noBeat_target_depth_le_one

end FiniteTopology.WeakTwoThirteenEightTallBoundary
