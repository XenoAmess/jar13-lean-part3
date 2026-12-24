module

public import FiniteTopologyThreeMaximalBases733
import all FiniteTopologyLSMaximalAttachmentCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee ObstructionStructure
open private MaximalBase MaximalTops below_maximalBase two_maximal_tops_of_noBeat from
  FiniteTopologyLSMaximalAttachmentCoverage

universe u

/-- A specified labelling of the old points suffices. Only the new layer is sorted. -/
theorem attach_at_prescribed_base {n k : Nat} {P : Type u} [Fintype P] [PartialOrder P] [DecidableEq P]
    (size : Fintype.card P = n + k) (topCount : (maxima P).card = k)
    (nontrivial : 1 < n + k) (connected : orderComponentCount P = 1) (clean : NoBeat P)
    {base : Rows} (oldOrder : StrictOrder n base) (baseIso : CategoryOrder oldOrder ≃o Base P) :
    ∃ lower : Fin k → Nat, BeatFreeMaximalAttachment n k base lower ∧
      ∃ h : StrictOrder (n + k) (maximalAttachmentRows n k base lower),
        Nonempty (CategoryOrder h ≃o P) := by
  classical
  let _ : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let _ : Fintype (MaximalBase P) := Fintype.ofFinite _
  let _ : Fintype (MaximalTops P) := Fintype.ofFinite _
  let topSubtype : MaximalTops P ≃ (maxima P : Finset P) :=
    Equiv.subtypeEquivRight (fun _ => mem_maxima.symm)
  have tops : Fintype.card (MaximalTops P) = k :=
    (Fintype.card_congr topSubtype).trans ((Fintype.card_coe _).trans topCount)
  let partition : MaximalBase P ⊕ MaximalTops P ≃ P :=
    (Equiv.sumComm _ _).trans (Equiv.sumCompl IsMax)
  let oldTopIso : Fin k ≃ MaximalTops P := (Fintype.equivFinOfCardEq tops).symm
  let lowerPred (t : MaximalTops P) (j : Nat) : Bool :=
    if hj : j < n then decide ((baseIso ⟨j, hj⟩).val < t.val) else false
  let lowerMask (t : MaximalTops P) : Nat := extensionMask (lowerPred t) n
  let topSort := Tuple.sort (lowerMask ∘ oldTopIso)
  let topIso : Fin k ≃ MaximalTops P := topSort.trans oldTopIso
  let lower : Fin k → Nat := lowerMask ∘ topIso
  have below (i : Fin n) (t : Fin k) :
      (lower t).testBit i = true ↔ (baseIso i).val < (topIso t).val := by
    simp [lower, lowerMask, lowerPred, testBit_extensionMask, i.isLt]
  have baseLT (i j : Fin n) : strict base i j = true ↔ (baseIso i).val < (baseIso j).val :=
    baseIso.lt_iff_lt.symm
  have allBits : BeatFreeMaximalAttachment n k base lower := by
    constructor
    · exact Tuple.monotone_sort (lowerMask ∘ oldTopIso)
    · intro t
      exact extensionMask_bound _ _
    · intro t zero
      obtain ⟨y, _, comparability⟩ := exists_comparable_ne_of_connected (topIso t).val connected
      have hy : y < (topIso t).val := comparability.resolve_right
        (fun lt => below_maximalBase lt (topIso t).property)
      obtain ⟨i, hi⟩ := baseIso.surjective ⟨y, below_maximalBase hy⟩
      have bit := (below i t).mpr (by rw [hi]; exact hy)
      simp [zero] at bit
    · intro t
      apply lowerMaskCheck_iff.mpr
      intro i j ij jt
      exact (below i t).mpr ((baseLT i j).mp ij |>.trans ((below j t).mp jt))
    · intro t i equal
      apply (clean (topIso t).val).2
      have tip : (baseIso i).val < (topIso t).val := by
        apply (below i t).mp
        rw [equal]
        exact (testBit_principalLower base i i).mpr (Or.inl rfl)
      refine ⟨(baseIso i).val, tip, fun z hz => ?_⟩
      obtain ⟨j, hj⟩ := baseIso.surjective ⟨z, below_maximalBase hz⟩
      have bit : (lower t).testBit (show Fin n from j).val = true := (below j t).mpr (by rw [hj]; exact hz)
      rw [equal] at bit
      have le : (baseIso j).val ≤ (baseIso i).val :=
        ((testBit_principalLower base i j).mp bit).elim
          (fun eq => by rw [eq]) (fun lt => ((baseLT j i).mp lt).le)
      simpa only [hj] using le
    · intro i maximal
      have m : ∀ y : MaximalBase P, ¬ baseIso i < y := by
        intro y lt
        obtain ⟨j, rfl⟩ := baseIso.surjective y
        have bit := (baseLT i j).mpr lt
        simp [maximal j] at bit
      obtain ⟨s, t, distinct, hs, ht⟩ := two_maximal_tops_of_noBeat clean (baseIso i) m
      refine ⟨topIso.symm s, topIso.symm t, fun eq => distinct (topIso.symm.injective eq), ?_, ?_⟩
      · exact (below i _).mpr (by simpa only [Equiv.apply_symm_apply] using hs)
      · exact (below i _).mpr (by simpa only [Equiv.apply_symm_apply] using ht)
  let labels : Fin n ⊕ Fin k ≃ P := (baseIso.toEquiv.sumCongr topIso).trans partition
  have comparisons (i j : Fin n ⊕ Fin k) :
      maximalAttachmentRelation base lower i j = true ↔ labels i < labels j := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact baseLT i j
      | inr t => exact below i t
    | inr t =>
      cases j with
      | inl i =>
        exact iff_of_false (show ¬ false = true by decide) (fun lt => below_maximalBase lt (topIso t).property)
      | inr s =>
        exact iff_of_false (show ¬ false = true by decide) (fun lt => below_maximalBase lt (topIso t).property)
  let e : Fin (n + k) ≃ P := finSumFinEquiv.symm.trans labels
  have cmp (i j : Fin (n + k)) :
      strict (maximalAttachmentRows n k base lower) i j = true ↔ e i < e j := by
    have relation := strict_maximalAttachmentRows base lower (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    simp only [Equiv.apply_symm_apply] at relation
    rw [relation]
    exact comparisons (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  have order : StrictOrder (n + k) (maximalAttachmentRows n k base lower) := by
    constructor
    · intro i
      cases hi : strict (maximalAttachmentRows n k base lower) i i with
      | false => rfl
      | true => exact (lt_irrefl _ ((cmp i i).mp hi)).elim
    · intro i j l ij jl
      exact (cmp i l).mpr (((cmp i j).mp ij).trans ((cmp j l).mp jl))
  refine ⟨lower, allBits, order, ⟨⟨e, fun {i j} => ?_⟩⟩⟩
  let a : Fin (n + k) := i
  let b : Fin (n + k) := j
  change e a ≤ e b ↔ a = b ∨ strict (maximalAttachmentRows n k base lower) a.val b.val = true
  exact le_iff_eq_or_lt.trans (or_congr e.apply_eq_iff_eq (cmp a b).symm)

/-- A sublist may be chosen with extra information on this specific space. -/
theorem attach_on_sublist {n k : Nat} {P : Type u} [Fintype P] [PartialOrder P] [DecidableEq P]
    (size : Fintype.card P = n + k) (topCount : (maxima P).card = k)
    (nontrivial : 1 < n + k) (connected : orderComponentCount P = 1) (clean : NoBeat P)
    {roster : List Rows}
    (onList : ∃ base ∈ roster, ∃ h : StrictOrder n base, Nonempty (CategoryOrder h ≃o Base P)) :
    ∃ base ∈ roster, ∃ lower : Fin k → Nat, BeatFreeMaximalAttachment n k base lower ∧
      ∃ h : StrictOrder (n + k) (maximalAttachmentRows n k base lower),
        Nonempty (CategoryOrder h ≃o P) := by
  obtain ⟨base, mem, h, ⟨e⟩⟩ := onList
  exact ⟨base, mem, attach_at_prescribed_base size topCount nontrivial connected clean h e⟩

#print axioms attach_at_prescribed_base
#print axioms attach_on_sublist
end FiniteTopology.ExposedUpBeats
