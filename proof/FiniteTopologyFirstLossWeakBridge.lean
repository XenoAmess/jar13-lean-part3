module

public import FiniteTopologyFirstLossWeakRows
public import FiniteTopologyFirstLossNoLink

@[expose] public section

namespace FiniteTopology.FirstLossInventory
open FirstLossMatrix Topology
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 62000
universe w

theorem plain_eq : plain = basic.map (List.map Prod.fst) := by rfl
theorem boxed_eq : boxed = withBoxes.map (List.map Prod.fst) := by rfl

variable {Y : Type w} [PartialOrder Y] {d : Rows}

theorem reflect {o : StrictOrder 12 (strip d)} (e : CategoryOrder o ≃o Y) :
    ∃ f : Yᵒᵈ ≃ Fin 12, Represents f d := by
  refine ⟨show Yᵒᵈ ≃ Fin 12 from e.symm.toEquiv,?_⟩
  intro x y
  let u : Y := x
  let v : Y := y
  have le : (e.symm u ≤ e.symm v) ↔ u ≤ v := e.symm.le_iff_le
  exact (reflexive_bit d o (e.symm u) (e.symm v)).trans le

theorem matrix_recorded {xs : List Rows} (column : xs ∈ plain ++ boxed)
    (row : d ∈ xs) (h : ∃ f : Y ≃ Fin 12, Represents f d) : Recorded Y := by
  obtain ⟨f,rep⟩ := h
  refine ⟨f,?_⟩
  rcases List.mem_append.mp column with left | right
  · rw [plain_eq] at left
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp left
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp row
    exact Or.inl ⟨z,hz,p,hp,rep⟩
  · rw [boxed_eq] at right
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp right
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp row
    exact Or.inr ⟨z,hz,p,hp,rep⟩

theorem weak_recorded (h : WeakRecord Y) : Recorded Y ∨ Recorded Yᵒᵈ := by
  obtain ⟨xs,col,d,row,o,direct | dual⟩ := h
  · obtain ⟨e⟩ := direct
    exact Or.inr (matrix_recorded col row (reflect e))
  · obtain ⟨e⟩ := dual
    exact Or.inl (matrix_recorded col row (reflect e))

theorem weak_exclusion {P : Type w} [PartialOrder P] [Finite P] {x : P}
    (weak : IsWeakPoint x)
    (live : ∀ v : {z : P // z ≠ x}, ∃ y : {z : P // z ≠ x},
       (x ≤ y.val ∨ y.val ≤ x) ∧ ¬ (v ≤ y ∨ y ≤ v))
    (h : WeakRecord {z : P // z ≠ x}) : False :=
  no_live weak live (weak_recorded h)

#print axioms plain_eq
#print axioms boxed_eq
#print axioms reflect
#print axioms matrix_recorded
#print axioms weak_recorded
#print axioms weak_exclusion
end FiniteTopology.FirstLossInventory