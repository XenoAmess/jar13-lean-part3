module

public import FiniteTopologyDeepEightInsertionAudit

@[expose] public section

deriving instance DecidableEq for FiniteTopology.DownUpDescriptor

namespace FiniteTopology.DeepEightCatalogue

/-- A complete list check can be replayed in consecutive bounded slices. -/
theorem all_eq_true_of_checked_slices {A : Type*} (check : A → Bool)
    (items : List A) (cut : Nat)
    (front : (items.take cut).all check = true) (back : (items.drop cut).all check = true) :
    items.all check = true := by
  calc
    items.all check = (items.take cut ++ items.drop cut).all check :=
      congrArg (fun items => items.all check) (List.take_append_drop cut items).symm
    _ = true := by simp only [List.all_append, front, back, Bool.and_self]

#print axioms all_eq_true_of_checked_slices

end FiniteTopology.DeepEightCatalogue
