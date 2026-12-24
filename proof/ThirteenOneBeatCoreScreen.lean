module

public import ThirteenOneBeatCorePairFilter
public import ThirteenOneBeatFastAnchor

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology ObstructionStructure

def countMaxima (n : Nat) (r : Rows) : Nat :=
  ((List.finRange n).filter fun x => (extensionAbove n r x.val) == 0).length

theorem countMaxima_eq {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    countMaxima n r = (maxima (CategoryOrder ord)).card := by
  classical
  let contains : Fin n → Bool := fun x => extensionAbove n r x.val == 0
  let labels := (List.finRange n).filter contains
  have size : labels.toFinset.card = labels.length :=
    List.toFinset_card_of_nodup ((List.nodup_finRange n).filter contains)
  have identify : (show Finset (CategoryOrder ord) from labels.toFinset) = maxima (CategoryOrder ord) := by
    ext x
    let i : Fin n := x
    change i ∈ labels.toFinset ↔ x ∈ maxima (CategoryOrder ord)
    simp only [labels,contains,List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,beq_iff_eq,mem_maxima]
    exact extensionAbove_eq_zero_iff_isMax ord x
  exact size.symm.trans (congrArg Finset.card identify)

def beatFree (n : Nat) (r : Rows) : Bool :=
  (List.finRange n).all fun x => !(beatWithin r (List.range n) x.val)

theorem beatFree_of_actual {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (core : NoBeat (CategoryOrder ord)) : beatFree n r = true := by
  apply List.all_eq_true.mpr
  intro x _
  cases eq : beatWithin r (List.range n) x.val
  · rfl
  · exact ((not_or.mpr (core x)) ((beatWithin_full_iff ord x).mp eq)).elim

def supportScreen (r : Rows) : Bool := (countMaxima 12 r == 8) && beatFree 12 r

structure CoreScreen where
  core : Rows
  retained : Bool
  left : Fin 12
  right : Fin 12
  deriving DecidableEq

def CoreScreen.verifies (screen : CoreScreen) : Bool :=
  if supportScreen screen.core then
    if screen.retained then true
    else (screen.left != screen.right) &&
      (extensionAbove 12 screen.core screen.left.val == 0) &&
      (extensionAbove 12 screen.core screen.right.val == 0) &&
      greedyBeatContraction screen.core 12 (lowerPairLive screen.core screen.left screen.right)
  else !screen.retained

theorem retained_of_actual_screen (s : CoreScreen)
    (checked : s.verifies = true) (order : StrictOrder 12 s.core)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder order)) 8)
    (core : NoBeat (CategoryOrder order)) (eight : (maxima (CategoryOrder order)).card = 8) :
    s.retained = true := by
  have sizes := (countMaxima_eq order).trans eight
  have passed : supportScreen s.core = true := by simp [supportScreen,sizes,beatFree_of_actual order core]
  by_cases h : s.retained = true
  · exact h
  · rw [CoreScreen.verifies, if_pos passed, if_neg h] at checked
    obtain ⟨earlier,certificate⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨before,rightMax⟩ := Bool.and_eq_true_iff.mp earlier
    obtain ⟨distinct,leftMax⟩ := Bool.and_eq_true_iff.mp before
    have differ : s.left ≠ s.right := bne_iff_ne.mp distinct
    have cover := ordinary_seven_of_supplied_pair order eight s.left s.right
      differ (beq_iff_eq.mp leftMax) (beq_iff_eq.mp rightMax) certificate
    exact (ordinary.2 7 (by decide) cover).elim

def keptRows (bank : List CoreScreen) : List Rows :=
  (bank.filter CoreScreen.retained).map CoreScreen.core

theorem actual_core_in_keptRows {r : Rows} {bank : List CoreScreen}
    (verified : bank.all CoreScreen.verifies = true) (entry : r ∈ bank.map CoreScreen.core)
    (ord : StrictOrder 12 r) (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 8)
    (core : NoBeat (CategoryOrder ord)) (eight : (maxima (CategoryOrder ord)).card = 8) :
    r ∈ keptRows bank := by
  obtain ⟨selected, member, rfl⟩ := List.mem_map.mp entry
  exact List.mem_map.mpr ⟨selected, List.mem_filter.mpr ⟨member,
    retained_of_actual_screen selected (List.all_eq_true.mp verified selected member) ord ordinary core eight⟩,rfl⟩

#print axioms actual_core_in_keptRows

end ThirteenNoBeatLayout.OneBeatCore
