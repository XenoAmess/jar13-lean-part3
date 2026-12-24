module

public import FiniteTopologyLSStableComponentAttainmentUpTo
public import FiniteTopologySmallLSStableTwoThroughThirteen
public import FiniteTopologyModernSharpDropProof
public import FiniteTopologyLSComputedEndpointSpectrum13OfCoresWithRetained

@[expose] public section

namespace FiniteTopology.MarkedOrder

open Topology

theorem weakTwoDepthBoundThrough13 : WeakTwoDepthBoundThrough13 := by
  intro P _ _ size stable
  have atTwo : HasOrdinaryCategory (WithLowerSet (IteratedSubdivision P 2)) 2 := by
    refine stable_category_attained_at_of_connected_covers_upTo 13 2 2 ?_ P size (by decide) stable
    intro Q _ _ _ card base paths s smallCategory hasCategory
    exact secondSubdivision_hasCategoricalOpenCover_of_small_stable_of_connected_card_le_thirteen
      Q card base paths smallCategory hasCategory
  exact (leastStableSubdivisionDepth_le_iff stable 2).mpr atTwo

#print axioms weakTwoDepthBoundThrough13

end FiniteTopology.MarkedOrder
