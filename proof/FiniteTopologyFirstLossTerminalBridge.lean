module

public import FiniteTopologyFirstLossSharedShapes
public import FiniteTopologyFirstLossUnmarked447

@[expose] public section

namespace FiniteTopology.FirstLossInventory
open Topology
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
universe w

theorem terminal_identity : terminal = FirstLossUnmarked.models := by rfl

theorem terminal_listed {Y : Type w} [PartialOrder Y] (h : Terminal Y) :
    FirstLossUnmarked.Listed Y := by
  obtain ⟨r,hr,o,choice⟩ := h
  rw [terminal_identity] at hr
  refine ⟨r,hr,o,?_⟩
  rcases choice with direct | reverse
  · exact Or.inl direct
  · obtain ⟨f⟩ := reverse
    exact Or.inr ⟨f.dual⟩

theorem terminal_exclusion {P : Type w} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    {a : Nat} (weak : IsWeakPoint x) (hit : Terminal {q : P // q ≠ x})
    (before : OrderCategoryDepthAt P 2 2 a 1)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} 2 2 3 2) : False :=
  FirstLossUnmarked.excludes weak (terminal_listed hit) before after

#print axioms terminal_identity
#print axioms terminal_listed
#print axioms terminal_exclusion
end FiniteTopology.FirstLossInventory