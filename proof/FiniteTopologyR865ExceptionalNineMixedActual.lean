module

public import FiniteTopologyR865ExceptionalNineMixedTerminal
public import FiniteTopologyLSCheckedPermutation

@[expose] public section

namespace FiniteTopology.R865ExceptionalNineFirstLoss
open Topology

set_option maxHeartbeats 0
set_option maxRecDepth 55000

universe u

def exceptionalRows : Rows := [480, 480, 496, 496, 384, 0, 0, 0, 0]

theorem excludes_actual_first_cover_over_exceptional_nine
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x)
    (cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {ord : StrictOrder 9 exceptionalRows} (labels : CategoryOrder ord ≃o t) :
    False := by
  obtain ⟨same⟩ := orderIso_of_checkedPermutation (p := [7,8,5,6,4,0,1,2,3])
    order ord (by decide +kernel)
  exact original_fixed_cocycle_denial
    (firstMixedCocycleColouring_of_labelled_survivor_core weak cover path order
      (same.trans labels))

#print axioms excludes_actual_first_cover_over_exceptional_nine

end FiniteTopology.R865ExceptionalNineFirstLoss
