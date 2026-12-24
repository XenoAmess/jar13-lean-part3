module

public import FiniteTopologyR865NineOriginalRosterClosed
public import FiniteTopologyR865NineOriginalAllDispositions

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

set_option maxHeartbeats 0
set_option maxRecDepth 80000


open Topology

universe u

theorem exceptional_nine_survivor_classification : ExceptionalNineSurvivorClassification.{u} :=
  exceptional_nine_of_original_dispositions
    (by
      intro Q _ _ size core connected
      exact covers_original_nine_roster size core connected)
    original_nine_all_dispositions

theorem no_actual_first_cover_rise_through_ten
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 10) (connected : orderComponentCount P = 1) (weak : IsWeakPoint x)
    (sourceCover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    {w b j : Nat} (deeper : 1 < j)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} w 2 b j) : False :=
  no_actual_first_cover_rise_through_ten_of_nine_classification
    exceptional_nine_survivor_classification small connected weak sourceCover deeper after

#print axioms exceptional_nine_survivor_classification
#print axioms no_actual_first_cover_rise_through_ten


end FiniteTopology.R865SortedCorePrefix
