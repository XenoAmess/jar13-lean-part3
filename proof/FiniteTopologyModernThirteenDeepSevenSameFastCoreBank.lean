module

public import FiniteTopologyModernThirteenDeepSevenSamePrefixCoreWords

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open Topology ObstructionStructure DeepSevenMaximalAttachments
open WeakDeletionFiveTwoLayout (listsNondecreasing ListsNondecreasing_mem)

set_option maxHeartbeats 0

def fastCoreBank (n k : Nat) : List Rows :=
  (prefixSparseWords n).flatMap fun low =>
    let base := triangularRows n (maskAt low)
    let choices := (List.range (2 ^ n)).filter (upperChoice n base)
    let masks := if k = 7 then permittedUpperLists (pairMasksAllowed n base) choices k
      else listsNondecreasing choices k
    masks.map fun top => maximalAttachmentRows n k base (maskAt top)

theorem sevenPeakCoreBank_mem_fast {n : Nat} {r : Rows} (listed : r ∈ sevenPeakCoreBank n) :
    r ∈ fastCoreBank n 7 := by
  obtain ⟨word,kept,atWord⟩ := List.mem_flatMap.mp listed
  apply List.mem_flatMap.mpr
  refine ⟨word,sparseBaseWords_mem_prefixSparseWords kept,?_⟩
  simpa only [ite_true] using atWord

theorem eightPeakCoreBank_mem_fast {n : Nat} {r : Rows} (listed : r ∈ sparseCoreBank n 8) :
    r ∈ fastCoreBank n 8 := by
  obtain ⟨word,kept,atWord⟩ := List.mem_flatMap.mp listed
  apply List.mem_flatMap.mpr
  refine ⟨word,sparseBaseWords_mem_prefixSparseWords kept,?_⟩
  simpa only [show (8 : Nat) ≠ 7 by decide,ite_false] using atWord

theorem permittedUpperLists_forget_pairs {count : Nat} {compatible : Nat → Nat → Bool}
    {choices xs : List Nat}
    (selected : xs ∈ permittedUpperLists compatible choices count) :
    xs.length = count ∧ (∀ a ∈ xs, a ∈ choices) ∧ xs.Pairwise (· ≤ ·) := by
  induction count generalizing choices xs with
  | zero =>
    have equation : xs = [] := by simpa [permittedUpperLists] using selected
    subst xs
    simp
  | succ count ih =>
    obtain ⟨first,onList,built⟩ := List.mem_flatMap.mp selected
    obtain ⟨rest,restKept,rfl⟩ := List.mem_map.mp built
    obtain ⟨len,seen,ordered⟩ := ih restKept
    refine ⟨by simp [len],?_ ,List.pairwise_cons.mpr ⟨?_,ordered⟩⟩
    · intro x included
      rcases List.mem_cons.mp included with equality | before
      · exact equality.symm ▸ onList
      · exact (List.mem_filter.mp (seen x before)).1
    · intro x included
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp (seen x included)).2).1

theorem fastCoreBank_mem_original {n k : Nat} {r : Rows} (listed : r ∈ fastCoreBank n k) :
    r ∈ coreBank n k := by
  obtain ⟨word,kept,atWord⟩ := List.mem_flatMap.mp listed
  obtain ⟨raw,checks⟩ := List.mem_filter.mp (prefixSparseWords_mem_sparseBaseWords kept)
  have valid := (Bool.and_eq_true_iff.mp checks).1
  apply List.mem_flatMap.mpr
  refine ⟨word,raw,?_⟩
  have gates : baseValid n (triangularRows n (maskAt word)) = true := valid
  simp only [gates,ite_true]
  by_cases seven : k = 7
  · subst k
    simp only [ite_true] at atWord
    obtain ⟨xs,selected,rfl⟩ := List.mem_map.mp atWord
    obtain ⟨len,seen,ordered⟩ := permittedUpperLists_forget_pairs selected
    exact List.mem_map.mpr ⟨xs,len ▸ ListsNondecreasing_mem seen ordered,rfl⟩
  · simpa only [seven,ite_false] using atWord

def fastFixedCoreBank (size : Nat) : List Rows :=
  fastCoreBank (size - 7) 7 ++ fastCoreBank (size - 8) 8

theorem fastFixedCoreBank_mem_original {size : Nat} {r : Rows}
    (listed : r ∈ fastFixedCoreBank size) : r ∈ fixedCoreBank size := by
  rcases List.mem_append.mp listed with first | second
  · exact List.mem_append_left _ (fastCoreBank_mem_original first)
  · exact List.mem_append_right _ (fastCoreBank_mem_original second)

theorem fastFixedCoreBank_complete (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P]
    {n : Nat} (size : Fintype.card P = n) (large : 8 ≤ n)
    (peaks : (maxima P).card = 7 ∨ (maxima P).card = 8)
    (linked : orderComponentCount P = 1) (core : NoBeat P)
    (profile : OrderCategoryDepthAt P 2 2 7 2) :
    ∃ r ∈ fastFixedCoreBank n, ∃ ord : StrictOrder n r, Nonempty (CategoryOrder ord ≃o P) := by
  rcases peaks with seven | eight
  · have joined : n - 7 + 7 = n := Nat.sub_add_cancel (by omega)
    obtain ⟨r,listed,ord,label⟩ := sevenPeakCoreBank_complete P (size.trans joined.symm) seven linked core profile
    have assembly : ∃ ord : StrictOrder (n-7+7) r, Nonempty (CategoryOrder ord ≃o P) := ⟨ord,label⟩
    exact ⟨r,List.mem_append_left _ (sevenPeakCoreBank_mem_fast listed),joined ▸ assembly⟩
  · have joined : n - 8 + 8 = n := Nat.sub_add_cancel large
    obtain ⟨r,listed,ord,label⟩ := sparseCoreBank_complete P (size.trans joined.symm) eight (by omega) linked core
    have assembly : ∃ ord : StrictOrder (n-8+8) r, Nonempty (CategoryOrder ord ≃o P) := ⟨ord,label⟩
    exact ⟨r,List.mem_append_right _ (eightPeakCoreBank_mem_fast listed),joined ▸ assembly⟩

#print axioms fastCoreBank_mem_original
#print axioms fastFixedCoreBank_complete

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
