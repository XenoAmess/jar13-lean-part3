module

public import FiniteTopologyR490NoBeat426UpperTail
import all FiniteTopologyR490NoBeat426UpperTail
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open private columnCountOfUpperDegree from FiniteTopologyR490NoBeat426UpperTail

/-- No remaining column can pay back a known minimum-degree deficit beyond the
number of available positions. If none of the available columns improves that
particular difference, even a deficit of one is permanent. -/
def minimaDegreeImpossible (m remaining : Nat) (selected choices : List Nat) : Bool :=
  (List.range m).any fun i => (List.range m).any fun j =>
    decide (i ≤ j) &&
      decide (selected.countP (fun col => col.testBit i) >
        selected.countP (fun col => col.testBit j) +
          (if choices.any (fun col => !col.testBit i && col.testBit j) then remaining else 0))

theorem minimaDegreeSorted_false_of_impossible {n m remaining : Nat}
    {selected future choices : List Nat}
    (minima : m ≤ n) (width : (selected ++ future).length = n)
    (size : future.length = remaining) (available : ∀ col ∈ future, col ∈ choices)
    (reject : minimaDegreeImpossible m remaining selected choices = true) :
    Light.minimaDegreeSorted n m (Light.rowsFromLowerFast n (selected ++ future)) = false := by
  unfold minimaDegreeImpossible at reject
  obtain ⟨i, leftListed, leftRejected⟩ := List.any_eq_true.mp reject
  obtain ⟨j, rightListed, justified⟩ := List.any_eq_true.mp leftRejected
  obtain ⟨ordered, gap⟩ := Bool.and_eq_true_iff.mp justified
  have indexI : i < n := (List.mem_range.mp leftListed).trans_le minima
  have indexJ : j < n := (List.mem_range.mp rightListed).trans_le minima
  have leftDegree :
      Light.upperDegree n (Light.rowsFromLowerFast n (selected ++ future)) i =
        selected.countP (fun col => col.testBit i) + future.countP (fun col => col.testBit i) := by
    exact (columnCountOfUpperDegree (selected ++ future) width ⟨i, indexI⟩).trans List.countP_append
  have rightDegree :
      Light.upperDegree n (Light.rowsFromLowerFast n (selected ++ future)) j =
        selected.countP (fun col => col.testBit j) + future.countP (fun col => col.testBit j) := by
    exact (columnCountOfUpperDegree (selected ++ future) width ⟨j, indexJ⟩).trans List.countP_append
  apply Bool.eq_false_iff.mpr
  intro sorting
  have valid := List.all_eq_true.mp (List.all_eq_true.mp sorting i leftListed) j rightListed
  have order : i ≤ j := of_decide_eq_true ordered
  have degrees :
      Light.upperDegree n (Light.rowsFromLowerFast n (selected ++ future)) i ≤
        Light.upperDegree n (Light.rowsFromLowerFast n (selected ++ future)) j := by
    simpa only [order, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] using valid
  rw [leftDegree, rightDegree] at degrees
  have arithmetic := of_decide_eq_true gap
  cases recovers : choices.any (fun col => !col.testBit i && col.testBit j) with
  | true =>
      simp [recovers] at arithmetic
      have newRight : future.countP (fun col => col.testBit j) ≤ remaining :=
        List.countP_le_length.trans_eq size
      omega
  | false =>
      simp [recovers] at arithmetic
      have every : ∀ col ∈ future, col.testBit j = true → col.testBit i = true := by
        intro col per reuse
        cases bit : col.testBit i with
        | true => rfl
        | false =>
            have witness : choices.any (fun col => !col.testBit i && col.testBit j) = true :=
              List.any_eq_true.mpr
              ⟨col, available col per, show (!col.testBit i && col.testBit j) = true by simp [bit, reuse]⟩
            rw [recovers] at witness
            contradiction
      have more : future.countP (fun col => col.testBit j) ≤ future.countP (fun col => col.testBit i) :=
        List.countP_mono_left every
      omega

theorem noBeatCheckFast_true_of_impossible {n m k a remaining : Nat}
    {sources targets : List Light.Rows} {selected future choices : List Nat}
    (minima : m ≤ n+1) (width : (selected ++ future).length = n+1)
    (size : future.length = remaining) (available : ∀ col ∈ future, col ∈ choices)
    (reject : minimaDegreeImpossible m remaining selected choices = true) :
    Light.noBeatCheckFast n m k a sources targets
      (Light.rowsFromLowerFast (n+1) (selected ++ future)) = true := by
  simp only [Light.noBeatCheckFast, minimaDegreeSorted_false_of_impossible
    minima width size available reject, Bool.not_false, Bool.true_or]

#print axioms minimaDegreeSorted_false_of_impossible
#print axioms noBeatCheckFast_true_of_impossible

end FiniteTopology.R490FloorChecks
