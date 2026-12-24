module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim534Catalogue
public import FiniteTopologyLSWeakDeletionHighTargetLowDim534GeometryRoster

@[expose] public section

namespace FiniteTopology.HighTarget

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
/-- The archived geometry uses the fixed certificate row order. -/
theorem lowDim534GeometryRepresentatives_eq :
    lowDim534GeometryRepresentatives = lowDim534Representatives := by
  apply Array.toList_inj.mp
  simp only [lowDim534GeometryRepresentatives, lowDim534Representatives,
    Array.toList_append, List.toList_toArray] <;> rfl

#print axioms lowDim534GeometryRepresentatives_eq

end FiniteTopology.HighTarget
