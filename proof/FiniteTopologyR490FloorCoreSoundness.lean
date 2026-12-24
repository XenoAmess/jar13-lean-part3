module

public import FiniteTopologyR490FloorMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyWeakPointSpace
public import FiniteTopologyGreedyWeakCheck

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open Topology ObstructionStructure WeakDeletionLevelLayouts WeakDeletionMaskedBeat
open WeakTwoBlockDrop

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

private theorem pairCheck_sound {n k : Nat} {r : Rows} (ord : StrictOrder n r)
    (checked : pairCheck n r = true) (count : maxCount n r = k + 1) :
    HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) k := by
  obtain ⟨a, _, left⟩ := List.any_eq_true.mp checked
  obtain ⟨ha, choice⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨b, _, right⟩ := List.any_eq_true.mp choice
  obtain ⟨⟨different, hb⟩, reduced⟩ :=
    (Bool.and_eq_true_iff.mp right).imp_left Bool.and_eq_true_iff.mp
  have ne : (show CategoryOrder ord from a) ≠ b := by
    change a ≠ b
    exact bne_iff_ne.mp different
  let f := pairFilter r a b
  have within : ∀ v ∈ (List.range n).filter f, v < n :=
    fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
  have room : ((List.range n).filter f).length ≤ n + 1 := by
    simpa using (List.length_filter_le f (List.range n)).trans (by simp : (List.range n).length ≤ n + 1)
  have active := (greedyBeatContraction_iff ord (fuel := n)
    (List.nodup_range.filter f) within room).mp reduced
  have upper := (activeContractible_full_filter_iff ord f
    (fun x => ord.toPartialOrder.le x a ∨ ord.toPartialOrder.le x b) (fun x => by
      change f x.val = true ↔ (x = a ∨ strict r x.val a.val = true) ∨
        (x = b ∨ strict r x.val b.val = true)
      simp [f, pairFilter, Bool.or_eq_true, Fin.ext_iff])).mp active
  have chart := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair
    ((noSuccessor_iff ord a).mp ha) ((noSuccessor_iff ord b).mp hb) ne
    ((contractible_upperSet_iff_lowerSet _).mp upper)
  rw [← maxCount_eq ord, count] at chart
  exact chart


private theorem mem_expandRows {n : Nat} {r : Rows} (ord : StrictOrder n r)
    {active : List (Fin n)} {x : CategoryOrder ord} :
    (show Fin n from x) ∈ expandRows r active ↔
      ∃ y : CategoryOrder ord, (show Fin n from y) ∈ active ∧ (x ≤ y ∨ y ≤ x) := by
  let i : Fin n := x
  change i ∈ (List.finRange n).filter _ ↔ _
  simp only [List.mem_filter,List.mem_finRange,true_and,List.any_eq_true,
    Bool.or_eq_true,beq_iff_eq]
  constructor <;> intro h <;> obtain ⟨y,member,rel⟩ := h <;> refine ⟨y,member,?_⟩ <;>
    change _ at rel ⊢ <;> change (x = y ∨ strict r x.val y.val = true) ∨
      (y = x ∨ strict r y.val x.val = true) at * <;> tauto

private theorem connected_not_disconnected {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (x : CategoryOrder ord) (conn : ∀ y, (comparabilitySetoid (CategoryOrder ord)).r y x) :
    disconnectedRow n r = false := by
  cases n with
  | zero => rfl
  | succ n =>
    apply Bool.eq_false_iff.mpr
    intro result
    let base : CategoryOrder ord := (show Fin (n+1) from 0)
    let live := floodRows r (show Fin (n+1) from base) (n+1)
    change (!(List.finRange (n+1)).all live.contains && expandRows r live == live) = true at result
    obtain ⟨missed, fixed⟩ := Bool.and_eq_true_iff.mp result
    have same := beq_iff_eq.mp fixed
    have initial (fuel : Nat) : (show Fin (n+1) from base) ∈ floodRows r base fuel := by
      induction fuel with
      | zero => exact List.mem_singleton_self _
      | succ count prior =>
        exact (mem_expandRows ord).mpr ⟨base,prior,Or.inl le_rfl⟩
    have closes {i j : CategoryOrder ord} (path : (comparabilitySetoid _).r i j) :
        (show Fin (n+1) from j) ∈ live → (show Fin (n+1) from i) ∈ live := by
      induction path with
      | refl => exact id
      | @tail y z path edge ih =>
        intro inLive
        apply ih
        rw [← same]
        exact (mem_expandRows ord).mpr ⟨z,inLive,edge⟩
    have total : (List.finRange (n+1)).all live.contains = true := by
      apply List.all_eq_true.mpr
      intro i _
      exact List.contains_iff_mem.mpr (closes ((comparabilitySetoid (CategoryOrder ord)).trans (conn i)         ((comparabilitySetoid (CategoryOrder ord)).symm (conn base))) (initial (n+1)))
    simp [total] at missed

theorem coreValid {n m k a : Nat} {r : Rows} (ord : StrictOrder n r) (positive : 0 < a)
    (sorted : minimaDegreeSorted n m r = true) (count : maxCount n r = k)
    (core : NoBeat (CategoryOrder ord))
    (x : CategoryOrder ord) (conn : ∀ y, (comparabilitySetoid (CategoryOrder ord)).r y x)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) a) :
    coreRejected n m k a r = false := by
  apply Bool.eq_false_iff.mpr
  intro gate
  simp only [coreRejected, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at gate
  rcases gate with (((wrong | maximaWrong) | (beat | disconnected)) | ⟨equal,pair⟩)
  · simp [sorted] at wrong
  · exact (bne_iff_ne.mp maximaWrong) count
  · obtain ⟨v,_,hit⟩ := List.any_eq_true.mp beat
    rw [maskedBeat_eq,activePoints_fullMask] at hit
    exact (((beatWithin_full_iff ord v).mp hit).elim (core v).1 (core v).2)
  · rw [connected_not_disconnected ord x conn] at disconnected
    contradiction
  · subst k
    exact ordinary.2 (a-1) (by omega)
      (pairCheck_sound ord pair (show maxCount n r = (a-1)+1 by omega))

theorem count_of_iso {P : Type*} [Fintype P] [PartialOrder P] {n k : Nat}
    {r : Rows} (ord : StrictOrder n r) (iso : CategoryOrder ord ≃o P) (count : (maxima P).card = k) :
    maxCount n r = k := by
  have matchMax (x : CategoryOrder ord) : x ∈ maxima (CategoryOrder ord) ↔ iso x ∈ maxima P := by
    rw [mem_maxima,mem_maxima]
    exact (OrderIso.isMax_apply iso).symm
  have same : (maxima (CategoryOrder ord)).card = (maxima P).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (iso.toEquiv.subtypeEquiv matchMax)
  exact (maxCount_eq ord).trans (same.trans count)

#print axioms coreValid
#print axioms count_of_iso

end FiniteTopology.R490FloorChecks
