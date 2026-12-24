module

public import FiniteTopologyR490MiddleSupportDegreeOrderedLayouts
public import FiniteTopologyR490MiddleDegreeCutoffLight
public import FiniteTopologyR490NoBeatCoverLightIndexSound
import all FiniteTopologyR490NoBeat426UpperTail
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts
open private columnCountOfUpperDegree from FiniteTopologyR490NoBeat426UpperTail

theorem no_ordered_middle_degree_of_impossible {n m t remaining : Nat}
    {base selected future choices : List Nat}
    (heads : m+t ≤ n) (width : (selected ++ future).length = n)
    (size : future.length = remaining) (available : ∀ col ∈ future, col ∈ choices)
    (reject : Light.middleDegreeImpossible m t remaining base selected choices = true)
    (valid : MiddleDegreeTiesSorted n m t base (rowsFromLower n (selected ++ future))) : False := by
  unfold Light.middleDegreeImpossible at reject
  obtain ⟨i, _, conflicts⟩ := List.any_eq_true.mp reject
  obtain ⟨j, _, inconsistent⟩ := List.any_eq_true.mp conflicts
  simp only [Bool.and_eq_true, decide_eq_true_eq] at inconsistent
  obtain ⟨⟨before, tied⟩, deficit⟩ := inconsistent
  have rank := valid i j before tied
  have degree (label : Fin t) :
      upperDegree n (rowsFromLower n (selected ++ future)) (m+label.val) =
        selected.countP (fun col => col.testBit (m+label.val)) +
          future.countP (fun col => col.testBit (m+label.val)) := by
    have bounded : m+label.val < n := by have := label.isLt; omega
    rw [← lightRowsFromLower_eq,← lightUpperDegree_eq]
    exact (columnCountOfUpperDegree (selected ++ future) width ⟨m+label.val,bounded⟩).trans
      List.countP_append
  simp only [degree] at rank
  cases repairs : choices.any (fun col => col.testBit (m+i.val) && !col.testBit (m+j.val)) with
  | true =>
    simp only [repairs, ite_true] at deficit
    have total : future.countP (fun col => col.testBit (m+i.val)) ≤ remaining :=
      List.countP_le_length.trans_eq size
    omega
  | false =>
    simp only [repairs, Bool.false_eq_true, ite_false, add_zero] at deficit
    have every : ∀ col ∈ future, col.testBit (m+i.val) = true → col.testBit (m+j.val) = true := by
      intro col listed withI
      cases test : col.testBit (m+j.val) with
      | true => rfl
      | false =>
        have found : choices.any (fun col => col.testBit (m+i.val) && !col.testBit (m+j.val)) =
            true := by
          exact List.any_eq_true.mpr ⟨col, available col listed, by simp [withI,test]⟩
        rw [repairs] at found
        contradiction
    have total : future.countP (fun col => col.testBit (m+i.val)) ≤
        future.countP (fun col => col.testBit (m+j.val)) := List.countP_mono_left every
    omega

#print axioms no_ordered_middle_degree_of_impossible

end FiniteTopology.R490FloorChecks