module

public import FiniteTopologyModernThirteenDeepSevenSameOrdinaryIntermediateTransport

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open DeepEightCatalogue

structure OrdinaryRoute (n : Nat) where
  row : Rows
  label : MarkedRelabel n
  target : Nat

def OrdinaryRoute.check {n : Nat} [NeZero n] (route : OrdinaryRoute n) (models : Array Rows) : Bool :=
  match models[route.target]? with
  | some known => decide (route.label.correct route.row known 0 (route.label.labels.get 0))
  | none => false

theorem OrdinaryRoute.sound {n : Nat} [NeZero n] {models : List Rows}
    {route : OrdinaryRoute n} (checked : route.check models.toArray = true)
    (order : StrictOrder n route.row) :
    ∃ known ∈ models, ∃ canon : StrictOrder n known, Nonempty (CategoryOrder order ≃o CategoryOrder canon) := by
  unfold OrdinaryRoute.check at checked
  split at checked
  next known located =>
    rw [List.getElem?_toArray] at located
    obtain ⟨ord,rename,_⟩ := MarkedRelabel.correct_sound (of_decide_eq_true checked) order
    exact ⟨known,List.mem_of_getElem? located,ord,⟨rename⟩⟩
  next absent => simp at checked

theorem ordinary_routed_by_lookup {n : Nat} [NeZero n] {models : List Rows}
    (index : Nat → Option {route : OrdinaryRoute n // route.check models.toArray = true})
    (indices : List Nat) {row : Rows}
    (found : row ∈ indices.filterMap fun i => (index i).map (fun hit => hit.val.row))
    (order : StrictOrder n row) :
    ∃ known ∈ models, ∃ canon : StrictOrder n known,
      Nonempty (CategoryOrder order ≃o CategoryOrder canon) := by
  obtain ⟨i,_,located⟩ := List.mem_filterMap.mp found
  cases h : index i with
  | none => simp [h] at located
  | some route =>
    have eq : route.val.row = row := by simpa [h] using located
    subst row
    exact OrdinaryRoute.sound route.property order

#print axioms OrdinaryRoute.sound
#print axioms ordinary_routed_by_lookup

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

