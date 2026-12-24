module

public import FiniteTopologyR865OriginalNoBeat427OrderedFirstWindow

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

theorem original427_ordered_prefix_of_first_windows (baseIndex : Nat)
    (checked : ∀ i < (original427PrefixChoices baseIndex).length,
      original427OrderedFirstWindow baseIndex i 1 = true) :
    original427OrderedPrefixCheck baseIndex = true := by
  rw [original427_ordered_prefix_eq_first_checks]
  apply List.all_eq_true.mpr
  intro col member
  obtain ⟨i, bound, atIndex⟩ := List.mem_iff_getElem.mp member
  have decision := checked i bound
  unfold original427OrderedFirstWindow at decision
  rw [List.drop_eq_getElem_cons bound] at decision
  simpa only [atIndex, List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil,
    Bool.and_true] using decision

#print axioms original427_ordered_prefix_of_first_windows

end FiniteTopology.WeakDeletionAddSixNoBeat
