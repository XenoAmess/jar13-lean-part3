module

public import FiniteTopologyModernTwelveSevenCoreLevels
public import FiniteTopologyBeatDescriptorEnumeration

@[expose] public section

set_option linter.style.haveILetI false

namespace FiniteTopology.DeepSevenMaximalAttachments

open FiniteTopology ObstructionStructure

universe u

private theorem sort_finite {P : Type*} {n : Nat} (f : P → Nat) (initial : Fin n ≃ P) :
    ∃ e : Fin n ≃ P, Monotone (f ∘ e) := by
  let le (i j : Fin n) := decide (f (initial i) ≤ f (initial j))
  let sorted := (List.finRange n).mergeSort le
  have perm : sorted.Perm (List.finRange n) := List.mergeSort_perm _ _
  have len : sorted.length = n := perm.length_eq.trans List.length_finRange
  let get (i : Fin n) : Fin n := sorted.get (Fin.cast len.symm i)
  have inject : Function.Injective get := by
    intro i j eq
    have nd := perm.nodup_iff.mpr (List.nodup_finRange n)
    have hj := nd.get_inj_iff.mp eq
    exact Fin.ext (congrArg (fun z : Fin sorted.length => z.val) hj)
  have surj : Function.Surjective get := Finite.surjective_of_injective inject
  let reindex := Equiv.ofBijective get ⟨inject,surj⟩
  refine ⟨reindex.trans initial,?_⟩
  have trans (i j k : Fin n) (ij : le i j = true) (jk : le j k = true) : le i k = true := by
    change decide (f (initial i) ≤ f (initial k)) = true
    exact decide_eq_true ((of_decide_eq_true ij : f (initial i) ≤ f (initial j)).trans (of_decide_eq_true jk))
  have total (i j : Fin n) : (le i j || le j i) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have sorted_ok : List.Pairwise (fun i j => le i j = true) sorted :=
    List.pairwise_mergeSort (le := le) trans total (List.finRange n)
  intro i j leIJ
  rcases lt_or_eq_of_le leIJ with lt | rfl
  · have item := List.pairwise_iff_get.mp sorted_ok (Fin.cast len.symm i)
      (Fin.cast len.symm j) (show (Fin.cast len.symm i) < (Fin.cast len.symm j) from lt)
    exact of_decide_eq_true item
  · exact le_rfl


/-- Add a layer of incomparable maxima. Each mask is their strict lower ideal in the base. -/
def maximalAttachmentRelation {n k : Nat} (base : Rows) (lower : Fin k → Nat) :
    Fin n ⊕ Fin k → Fin n ⊕ Fin k → Bool
  | .inl i, .inl j => strict base i j
  | .inl i, .inr j => (lower j).testBit i
  | .inr _, _ => false

def maximalAttachmentRows (n k : Nat) (base : Rows) (lower : Fin k → Nat) : Rows :=
  List.ofFn (fun i : Fin (n + k) =>
    extensionMask (fun j => if hj : j < n + k then
      maximalAttachmentRelation base lower (finSumFinEquiv.symm i) (finSumFinEquiv.symm ⟨j, hj⟩)
      else false) (n + k))

theorem strict_maximalAttachmentRows {n k : Nat} (base : Rows) (lower : Fin k → Nat)
    (i j : Fin n ⊕ Fin k) :
    strict (maximalAttachmentRows n k base lower) (finSumFinEquiv i) (finSumFinEquiv j) =
      maximalAttachmentRelation base lower i j := by
  have low (x y : Fin (n + k)) :
      strict (maximalAttachmentRows n k base lower) x y =
        maximalAttachmentRelation base lower (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) := by
    simp [strict, maximalAttachmentRows, testBit_extensionMask, x.isLt, y.isLt]
  simpa only [Equiv.symm_apply_apply] using low (finSumFinEquiv i) (finSumFinEquiv j)

/-- These conditions follow from connectedness and the absence of beat points.
Distinct maximal labels are allowed to have equal lower ideals. -/
structure BeatFreeMaximalAttachment (n k : Nat) (base : Rows) (lower : Fin k → Nat) : Prop where
  sorted : Monotone lower
  bounded : ∀ t, lower t < 2 ^ n
  nonempty : ∀ t, lower t ≠ 0
  ideal : ∀ t, lowerMaskCheck n base (lower t) = true
  nonprincipal : ∀ (t : Fin k) (i : Fin n), lower t ≠ extensionPrincipalLower n base i
  twoTopNeighbors : ∀ i : Fin n, (∀ j : Fin n, strict base i j = false) →
    ∃ s t : Fin k, s ≠ t ∧ (lower s).testBit i = true ∧ (lower t).testBit i = true

private abbrev MaximalBase (P : Type u) [PartialOrder P] := {p : P // ¬ IsMax p}
private abbrev MaximalTops (P : Type u) [PartialOrder P] := {p : P // IsMax p}

private theorem below_maximalBase {P : Type u} [PartialOrder P] {x y : P} (h : x < y) :
    ¬ IsMax x := fun hx => (not_lt_of_ge (hx h.le)) h

private theorem two_maximal_tops_of_noBeat {P : Type u} [PartialOrder P] (clean : NoBeat P)
    (x : MaximalBase P) (maximal : ∀ y : MaximalBase P, ¬ x < y) :
    ∃ s t : MaximalTops P, s ≠ t ∧ x.val < s.val ∧ x.val < t.val := by
  obtain ⟨s, hs⟩ := not_isMax_iff.mp x.property
  have top (y : P) (hy : x.val < y) : IsMax y := by
    by_contra h
    exact maximal ⟨y, h⟩ hy
  have other : ∃ t : P, x.val < t ∧ s ≠ t := by
    by_contra! only
    exact (clean x.val).1 ⟨s, hs, fun z h => (only z h).le⟩
  obtain ⟨t, ht, different⟩ := other
  exact ⟨⟨s, top s hs⟩, ⟨t, top t ht⟩, fun eq => different (congrArg Subtype.val eq), hs, ht⟩

/-- A connected beat-free order is covered by one complete bank for its induced
order of nonmaximal points, followed by adjoining its entire maximal layer. -/
theorem covers_beatFreeMaximalAttachments {n k : Nat} {base : Rows}
    (P : Type u) [Fintype P] [PartialOrder P] [DecidableEq P]
    (size : Fintype.card P = n + k) (topCount : (maxima P).card = k)
    (nontrivial : 1 < n + k) (connected : orderComponentCount P = 1) (clean : NoBeat P)
    (oldOrder : StrictOrder n base)
    (baseIso : CategoryOrder oldOrder ≃o {p : P // ¬ IsMax p}) :
    ∃ lower : Fin k → Nat, BeatFreeMaximalAttachment n k base lower ∧
      ∃ h : StrictOrder (n + k) (maximalAttachmentRows n k base lower),
        Nonempty (CategoryOrder h ≃o P) := by
  classical
  letI : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  letI : Fintype (MaximalBase P) := Fintype.ofFinite _
  letI : Fintype (MaximalTops P) := Fintype.ofFinite _
  let topSubtype : MaximalTops P ≃ (maxima P : Finset P) :=
    Equiv.subtypeEquivRight (fun _ => mem_maxima.symm)
  have tops : Fintype.card (MaximalTops P) = k :=
    (Fintype.card_congr topSubtype).trans ((Fintype.card_coe _).trans topCount)
  let partition : MaximalBase P ⊕ MaximalTops P ≃ P :=
    (Equiv.sumComm _ _).trans (Equiv.sumCompl IsMax)
  obtain ⟨point⟩ : Nonempty P := inferInstance
  have noIsolated := nontrivial_connected_no_isolated point
    ((orderComponentCount_eq_one_iff_connected point).mp connected)
  let oldTopIso : Fin k ≃ MaximalTops P := (Fintype.equivFinOfCardEq tops).symm
  let lowerPred (t : MaximalTops P) (j : Nat) : Bool :=
    if hj : j < n then decide ((baseIso ⟨j, hj⟩).val < t.val) else false
  let lowerMask (t : MaximalTops P) : Nat := extensionMask (lowerPred t) n
  obtain ⟨topIso, monos⟩ := sort_finite lowerMask oldTopIso
  let lower : Fin k → Nat := lowerMask ∘ topIso
  have below (i : Fin n) (t : Fin k) :
      (lower t).testBit i = true ↔ (baseIso i).val < (topIso t).val := by
    simp [lower, lowerMask, lowerPred, testBit_extensionMask, i.isLt]
  have baseLT (i j : Fin n) : strict base i j = true ↔ (baseIso i).val < (baseIso j).val :=
    baseIso.lt_iff_lt.symm
  have allBits : BeatFreeMaximalAttachment n k base lower := by
    constructor
    · exact monos
    · intro t
      exact extensionMask_bound _ _
    · intro t zero
      obtain ⟨y, hy⟩ := not_isMin_iff.mp (show ¬ IsMin (topIso t).val from
        fun atMin => noIsolated _ ⟨atMin,(topIso t).property⟩)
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
  let ii : Fin (n + k) := i
  let jj : Fin (n + k) := j
  change e ii ≤ e jj ↔ ii = jj ∨ strict (maximalAttachmentRows n k base lower) ii jj = true
  exact le_iff_eq_or_lt.trans ((e.apply_eq_iff_eq).or (cmp ii jj).symm)

#print axioms strict_maximalAttachmentRows
#print axioms covers_beatFreeMaximalAttachments

end FiniteTopology.DeepSevenMaximalAttachments
