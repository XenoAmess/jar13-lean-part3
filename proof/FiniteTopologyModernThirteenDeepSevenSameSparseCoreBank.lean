module

public import FiniteTopologyModernThirteenDeepSevenSameAttachmentPairProjection

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open ObstructionStructure DeepSevenMaximalAttachments
open WeakDeletionFiveTwoLayout (listsNondecreasing ListsNondecreasing_mem)

set_option linter.style.haveILetI false
set_option maxHeartbeats 0

private theorem nonmaximal_of_below {P : Type*} [PartialOrder P] {x y : P} (h : x < y) :
    ¬ IsMax x := fun top => (not_lt_of_ge (top h.le)) h

theorem nonmaximal_suborder_has_no_down_beat {P : Type*} [PartialOrder P]
    (absent : NoBeat P) (x : {p : P // ¬ IsMax p}) : ¬ DownBeat x := by
  rintro ⟨d, before, greatest⟩
  apply (absent x.val).2
  refine ⟨d.val, before, ?_⟩
  intro z below
  exact greatest ⟨z,nonmaximal_of_below below⟩ below

/-- Check that no base point has a greatest strict predecessor. -/
def baseHasNoDownBeat (n : Nat) (r : Rows) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    !(strict r j i) || (List.finRange n).any fun k =>
      strict r k i && !(k == j || strict r k j)

theorem baseHasNoDownBeat_necessary {n : Nat} {r : Rows} (order : StrictOrder n r)
    (absent : ∀ x : CategoryOrder order, ¬ DownBeat x) : baseHasNoDownBeat n r = true := by
  classical
  simp only [baseHasNoDownBeat,List.all_eq_true,List.mem_finRange,true_implies]
  intro i j
  by_cases related : strict r j i = true
  · simp only [related,Bool.not_true,Bool.false_or,List.any_eq_true,List.mem_finRange,true_and]
    by_contra! none
    apply absent (show CategoryOrder order from i)
    refine ⟨(show CategoryOrder order from j),related,?_⟩
    intro z below
    have h := none (show Fin n from z)
    have relation : strict r (show Fin n from z) i = true := below
    simp only [relation,Bool.true_and] at h
    have yes : ((show Fin n from z) == j || strict r (show Fin n from z) j) = true := by
      by_contra no
      exact h (by simp [Bool.eq_false_iff.mpr no])
    change (show Fin n from z) = j ∨ strict r (show Fin n from z) j = true
    exact (Bool.or_eq_true_iff.mp yes).imp beq_iff_eq.mp id
  · simp [Bool.eq_false_iff.mpr related]

/-- Triangular words whose base is an order with no down beat point. -/
def sparseBaseWords (n : Nat) : List (List Nat) :=
  (baseWords n).filter fun low =>
    let base := triangularRows n (maskAt low)
    baseValid n base && baseHasNoDownBeat n base

def sparseCoreBank (n k : Nat) : List Rows :=
  (sparseBaseWords n).flatMap fun low =>
    let base := triangularRows n (maskAt low)
    let choices := (List.range (2 ^ n)).filter (upperChoice n base)
    (listsNondecreasing choices k).map fun top => maximalAttachmentRows n k base (maskAt top)

/-- Coordinates for the base and maximal attachments preserve the absence of down beats in the base. -/
theorem sparse_core_coordinates (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P]
    {n k : Nat} (size : Fintype.card P = n+k) (topCount : (maxima P).card = k)
    (nontrivial : 1 < n+k) (connected : orderComponentCount P = 1) (clean : NoBeat P) :
    ∃ lower : Fin n → Nat, (∀ i, lower i < 2 ^ i.val) ∧
      StrictOrder n (triangularRows n lower) ∧ baseHasNoDownBeat n (triangularRows n lower) = true ∧
      ∃ upper : Fin k → Nat, BeatFreeMaximalAttachment n k (triangularRows n lower) upper ∧
        ∃ ord : StrictOrder (n+k) (maximalAttachmentRows n k (triangularRows n lower) upper),
          Nonempty (CategoryOrder ord ≃o P) := by
  classical
  letI : Fintype {p : P // ¬ IsMax p} := Fintype.ofFinite _
  letI : Fintype {p : P // IsMax p} := Fintype.ofFinite _
  let toTops : {p : P // IsMax p} ≃ (maxima P : Finset P) :=
    Equiv.subtypeEquivRight (fun _ => mem_maxima.symm)
  have ntop : Fintype.card {p : P // IsMax p} = k :=
    (Fintype.card_congr toTops).trans ((Fintype.card_coe _).trans topCount)
  have nbase : Fintype.card {p : P // ¬ IsMax p} = n := by
    have total := Fintype.card_congr (Equiv.sumCompl (IsMax : P → Prop))
    rw [Fintype.card_sum,size,ntop] at total
    omega
  obtain ⟨lower,bounded,baseOrder,⟨baseIso⟩⟩ := triangular_coordinates {p : P // ¬ IsMax p} nbase
  obtain ⟨upper,valid,ord,iso⟩ :=
    covers_beatFreeMaximalAttachments P size topCount nontrivial connected clean baseOrder baseIso
  have noDown (x : CategoryOrder baseOrder) : ¬ DownBeat x := by
    rintro ⟨d,before,greatest⟩
    apply nonmaximal_suborder_has_no_down_beat clean (baseIso x)
    refine ⟨baseIso d,baseIso.lt_iff_lt.mpr before,?_⟩
    intro z below
    have carried : baseIso.symm z < x := baseIso.lt_iff_lt.mp
      (by simpa only [OrderIso.apply_symm_apply] using below)
    simpa only [OrderIso.apply_symm_apply] using baseIso.monotone (greatest (baseIso.symm z) carried)
  exact ⟨lower,bounded,baseOrder,baseHasNoDownBeat_necessary baseOrder noDown,upper,valid,ord,iso⟩

/-- The early test on the base retains all connected beat-free cores. -/
theorem sparseCoreBank_complete (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P]
    {n k : Nat} (size : Fintype.card P = n+k) (topCount : (maxima P).card = k)
    (nontrivial : 1 < n+k) (connected : orderComponentCount P = 1) (clean : NoBeat P) :
    ∃ r ∈ sparseCoreBank n k, ∃ ord : StrictOrder (n+k) r, Nonempty (CategoryOrder ord ≃o P) := by
  obtain ⟨lower,bounded,baseOrder,noDown,upper,valid,ord,iso⟩ :=
    sparse_core_coordinates P size topCount nontrivial connected clean
  refine ⟨_, ?_, ord, iso⟩
  apply List.mem_flatMap.mpr
  have baseSame : triangularRows n (maskAt (List.ofFn lower)) = triangularRows n lower :=
    congrArg (triangularRows n) (funext (maskAt_ofFn lower))
  refine ⟨List.ofFn lower, List.mem_filter.mpr ⟨baseWords_complete lower bounded,?_⟩,?_⟩
  · simpa only [baseSame, Bool.and_eq_true] using
      And.intro (baseValid_of_strict baseOrder) noDown
  · simp only [baseSame]
    apply List.mem_map.mpr
    refine ⟨List.ofFn upper,?_,congrArg (maximalAttachmentRows n k (triangularRows n lower))
      (funext (maskAt_ofFn upper))⟩
    have sorted : (List.ofFn upper).Pairwise (· ≤ ·) := by
      refine List.pairwise_iff_getElem.mpr ?_
      intro i j hi hj ij
      simp only [List.getElem_ofFn]
      exact valid.sorted (show i ≤ j from Nat.le_of_lt ij)
    have choices (value : Nat) (listed : value ∈ List.ofFn upper) :
        value ∈ (List.range (2 ^ n)).filter (upperChoice n (triangularRows n lower)) := by
      obtain ⟨t,rfl⟩ := List.mem_ofFn.mp listed
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (valid.bounded t), ?_⟩
      simp only [upperChoice, Bool.and_eq_true, bne_iff_ne]
      exact ⟨⟨valid.nonempty t,valid.ideal t⟩,
        List.all_eq_true.mpr fun i _ => bne_iff_ne.mpr (valid.nonprincipal t i)⟩
    simpa only [List.length_ofFn] using ListsNondecreasing_mem choices sorted

#print axioms nonmaximal_suborder_has_no_down_beat
#print axioms baseHasNoDownBeat_necessary
#print axioms sparse_core_coordinates
#print axioms sparseCoreBank_complete

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
