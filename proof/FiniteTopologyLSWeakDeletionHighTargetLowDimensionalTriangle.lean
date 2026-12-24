module

public import FiniteTopologyLSWeakDeletionHighTargetLowDimensionalPairGraph

@[expose] public section

namespace FiniteTopology.HighTarget

private theorem twoColors_shared (a b c : Fin 2) : a = b ∨ a = c ∨ b = c := by
  by_cases ab : a = b
  · exact Or.inl ab
  by_cases ac : a = c
  · exact Or.inr (Or.inl ac)
  exact Or.inr (Or.inr (by omega))

private theorem chartPartitionCheck_of_triangle {m : Nat} {groups : List (List (Fin m))}
    {a b c : Fin m} (ab : [a,b] ∈ groups) (ac : [a,c] ∈ groups) (bc : [b,c] ∈ groups) :
    chartPartitionCheck 2 groups = true := by
  apply List.all_eq_true.mpr
  intro assign _
  have accepted {u v : Fin m} (group : [u,v] ∈ groups) (same : assign u = assign v) :
      (groups.any fun g => (List.finRange 2).any fun k => g.all fun i => assign i == k) = true := by
    refine List.any_eq_true.mpr ⟨[u,v],group,?_⟩
    refine List.any_eq_true.mpr ⟨assign u,List.mem_finRange _,?_⟩
    simp [same]
  rcases twoColors_shared (assign a) (assign b) (assign c) with top | span | tail
  · exact accepted ab top
  · exact accepted ac span
  · exact accepted bc tail

private theorem shapePairs_of_edge {n : Nat} {rows : Rows}
    {a b : Fin (topLabels n rows).length}
    (checked : shapeEdge rows (noComparableMiddle n rows) (topLabel n rows a) (topLabel n rows b) = true) :
    (a,b) ∈ shapePairs n rows := by
  unfold shapePairs
  exact List.mem_flatMap.mpr ⟨a,List.mem_finRange _,
    List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨List.mem_finRange _,checked⟩,rfl⟩⟩

/-- Three incompatible pairs suffice to reject every assignment to two charts. -/
theorem lowDimensionalPairPartitionCheck_of_triangle {n : Nat} {rows : Rows}
    {a b c : Fin (topLabels n rows).length}
    (ab : shapeEdge rows (noComparableMiddle n rows) (topLabel n rows a) (topLabel n rows b) = true)
    (ac : shapeEdge rows (noComparableMiddle n rows) (topLabel n rows a) (topLabel n rows c) = true)
    (bc : shapeEdge rows (noComparableMiddle n rows) (topLabel n rows b) (topLabel n rows c) = true) :
    lowDimensionalPairPartitionCheck 2 n rows = true := by
  unfold lowDimensionalPairPartitionCheck
  exact chartPartitionCheck_of_triangle
    (List.mem_map.mpr ⟨(a,b),shapePairs_of_edge ab,rfl⟩)
    (List.mem_map.mpr ⟨(a,c),shapePairs_of_edge ac,rfl⟩)
    (List.mem_map.mpr ⟨(b,c),shapePairs_of_edge bc,rfl⟩)

#print axioms lowDimensionalPairPartitionCheck_of_triangle

end FiniteTopology.HighTarget
