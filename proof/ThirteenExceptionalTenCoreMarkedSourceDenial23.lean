module

public import ThirteenExceptionalTenCoreMarkedSourceDenial15
public import FiniteTopologyLSCheckedPermutation
public import FiniteTopologyDuality
public import FiniteTopologyLSThirteenRoofOrientation
import all FiniteTopologyDuality

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial23
open Topology ThirteenRoofOrientation

def rows : Rows := [1920, 3056, 3056, 3056, 0, 896, 2944, 0, 0, 0, 384, 640, 3968]

theorem denies (order : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let lead : StrictOrder 13 ThirteenExceptionalTenCoreMarkedSourceDenial15.rows := orderCheck_sound (by decide +kernel)
  have permutation :
      checkedPermutation 13 (dualRows 13 ThirteenExceptionalTenCoreMarkedSourceDenial15.rows) rows [4, 9, 8, 7, 0, 6, 5, 1, 2, 3, 10, 11, 12] = true := by
    decide +kernel
  obtain ⟨labels⟩ := orderIso_of_checkedPermutation lead.dualRows order permutation
  let flip : CategoryOrder lead.dualRows ≃o (CategoryOrder lead)ᵒᵈ := lead.dualRowsOrderIso
  let reversed : (CategoryOrder lead)ᵒᵈ ≃o CategoryOrder order := flip.symm.trans labels
  let firstLabels := (firstSubdivision_dual_orderIso (CategoryOrder lead)).trans
    (barycentricOrderIso reversed)
  intro cover
  exact ThirteenExceptionalTenCoreMarkedSourceDenial15.denies lead (cover.of_homeomorph (lowerSetHomeomorph firstLabels))

#print axioms denies
end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial23
