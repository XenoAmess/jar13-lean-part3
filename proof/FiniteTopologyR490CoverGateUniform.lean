module

public import FiniteTopologyR490ArchivedSortedCoverGate

@[expose] public section

namespace FiniteTopology.R490FloorChecks.CoverGate

/-- A uniform proof for all selected columns can discharge an original gate
branch without reevaluating the abandoned leaves. -/
theorem allCoverTopsLast_of_uniform (head : Nat) (choices : List (Nat × Nat)) (k : Nat)
    (state : CoverState) (test : List Nat → Bool)
    (passes : ∀ tops : List Nat, tops.length = k →
      (∀ value ∈ tops, ∃ column ∈ choices, column.1 = value) → test tops = true) :
    allCoverTopsLast head choices k state test = true := by
  induction k generalizing choices state test with
  | zero =>
      have empty : test [] = true := passes [] rfl (by simp)
      simp only [allCoverTopsLast, empty, Bool.or_true]
  | succ k ih =>
      cases k with
      | zero =>
          rw [allCoverTopsLast]
          split
          · rfl
          · apply List.all_eq_true.mpr
            intro last listed
            have tested : test [last.1] = true := by
              apply passes [last.1] rfl
              intro value found
              exact ⟨last, listed, (List.mem_singleton.mp found).symm⟩
            simp only [tested, Bool.or_true]
      | succ k =>
          rw [allCoverTopsLast]
          apply List.all_eq_true.mpr
          intro first listed
          apply ih
          intro tops length available
          apply passes (first.1 :: tops) (by simp only [List.length_cons, length])
          intro value used
          rcases List.mem_cons.mp used with same | other
          · exact ⟨first, listed, same.symm⟩
          · obtain ⟨col, present, key⟩ := available value other
            exact ⟨col, (List.mem_filter.mp present).1, key⟩

#print axioms allCoverTopsLast_of_uniform

end FiniteTopology.R490FloorChecks.CoverGate
