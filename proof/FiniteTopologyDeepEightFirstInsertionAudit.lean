module

public import FiniteTopologyDeepEightRelabelIntermediate

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightPositive

/-- A checked lift to the normalized roster of marked twelve-point orders. -/
structure IntermediateLift where
  index : Nat
  relabel : MarkedRelabel 12

structure IntermediateInput where
  descriptor : DownUpDescriptor
  lifts : List IntermediateLift

def IntermediateInput.check (base : Rows) (normalized : Array Rows)
    (entry : IntermediateInput) : Bool :=
  (List.finRange 12).all fun mark =>
    match entry.lifts[mark.val]? with
    | none => false
    | some lift =>
      match normalized[lift.index]? with
      | none => false
      | some target => decide (lift.relabel.correct (appendDownUp 11 base entry.descriptor) target mark 11)

theorem IntermediateInput.check_sound {base : Rows} {normalized : Array Rows} {entry : IntermediateInput}
    (verified : entry.check base normalized = true)
    (order : StrictOrder 12 (appendDownUp 11 base entry.descriptor)) (mark : Fin 12) :
    ∃ (index : Nat) (target : Rows), normalized[index]? = some target ∧ ∃ next : StrictOrder 12 target,
      ∃ e : CategoryOrder order ≃o CategoryOrder next, e mark = (11 : Fin 12) := by
  have checked := List.all_eq_true.mp verified mark (List.mem_finRange mark)
  split at checked
  next => simp at checked
  next lift listed =>
    split at checked
    next => simp at checked
    next target present =>
      obtain ⟨next, map, pin⟩ := MarkedRelabel.correct_sound (of_decide_eq_true checked) order
      exact ⟨lift.index, target, present, next, map, pin⟩

#print axioms IntermediateInput.check_sound

end FiniteTopology.DeepEightCatalogue
