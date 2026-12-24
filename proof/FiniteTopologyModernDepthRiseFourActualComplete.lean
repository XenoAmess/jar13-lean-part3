module

public import FiniteTopologyModernDepthRiseFourTargetCoordinateAll
public import FiniteTopologyModernDepthRiseFourTargetCocycleAll
public import FiniteTopologyModernDepthRiseFourTargetNoFirstAssembly
public import FiniteTopologyModernDepthRiseFourActual

@[expose] public section

namespace FiniteTopology.ModernDepthRise

open Topology MarkedOrder
open FirstCoverColours

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private theorem all_positions_checked : (List.range 302).all
    (fun i => decide (i ∈ FourTargetFirst.coordinatePositions ∨ i ∈ FourTargetCocycles.positions))
      = true := by decide +kernel

theorem target_core_denies_first_cover :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder FourCore.order) 1)) 2 := by
  apply FourTargetFirst.no_first_of_verified_clauses
  intro position clause observed
  have count : clauses.size = 302 := rfl
  have less : position < 302 := by
    by_contra advanced
    have none : clauses[position]? = none := Array.getElem?_eq_none (by omega)
    rw [observed] at none
    contradiction
  have recognized := of_decide_eq_true (List.all_eq_true.mp all_positions_checked position
    (List.mem_range.mpr less))
  rcases recognized with coordinate | cocycle
  · obtain ⟨box, yes, align⟩ := FourTargetFirst.coordinate_checked_at coordinate
    exact Or.inl ⟨box, yes, Option.some.inj (align.symm.trans observed)⟩
  · obtain ⟨row, yes, align⟩ := FourTargetCocycles.checked_at cocycle
    change row.check FourCore.order FourTargetFirst.facets = true at yes
    exact Or.inr ⟨row, yes, Option.some.inj (align.symm.trans observed)⟩

theorem realizes : HasAtlasProfile FourActual.witness 4 1 4 2 :=
  FourActual.realizes_of_core_first_cover_denial target_core_denies_first_cover

#print axioms target_core_denies_first_cover
#print axioms realizes

end FiniteTopology.ModernDepthRise
