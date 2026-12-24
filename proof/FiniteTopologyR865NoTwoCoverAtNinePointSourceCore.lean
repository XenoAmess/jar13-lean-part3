module

public import FiniteTopologyR865MinimumCoreSplit
public import FiniteTopologyR865OriginalBipartiteChartBound

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology

/-- The original bipartite chart bound excludes a two-chart deletion when
a thirteen-point source of ordinary category seven retracts to nine points. -/
theorem no_two_cover_at_nine_point_source_core
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {t : Finset P}
    (path : BeatDeletionPath Finset.univ t) (coreSize : Nat.card t = 9)
    (size : Nat.card P = 13) (x : P) (point : IsWeakPoint x)
    (connected : ∀ y, (comparabilitySetoid P).r y x)
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (cover : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) 2) : False := by
  obtain ⟨embed, project, split⟩ := split_bipartite_of_minimum_core
    path (by decide : 2 ≤ (7 : Nat)) coreSize x connected before
  have bound := ordinary_le_mul_sub_one_of_bipartite_split
    (s := 4) (by decide) (by decide) (by decide) embed project split (by omega) point cover
  omega

#print axioms no_two_cover_at_nine_point_source_core

end FiniteTopology.WeakTwoThirteenSevenTwoModern
