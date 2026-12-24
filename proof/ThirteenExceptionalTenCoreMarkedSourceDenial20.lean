module

public import ThirteenExceptionalTenCoreMarkedSourceDenial24
public import FiniteTopologyLSCheckedPermutation
public import FiniteTopologyDuality
public import FiniteTopologyLSThirteenRoofOrientation
import all FiniteTopologyDuality

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial20
open Topology ThirteenRoofOrientation

def rows : Rows := [1920, 1008, 1008, 3056, 0, 896, 896, 0, 0, 0, 384, 144, 3472]

theorem denies (order : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  let lead : StrictOrder 13 ThirteenExceptionalTenCoreMarkedSourceDenial24.rows := orderCheck_sound (by decide +kernel)
  have permutation :
      checkedPermutation 13 (dualRows 13 ThirteenExceptionalTenCoreMarkedSourceDenial24.rows) rows [4, 9, 8, 7, 0, 5, 6, 3, 1, 2, 11, 10, 12] = true := by
    decide +kernel
  obtain ⟨labels⟩ := orderIso_of_checkedPermutation lead.dualRows order permutation
  let flip : CategoryOrder lead.dualRows ≃o (CategoryOrder lead)ᵒᵈ := lead.dualRowsOrderIso
  let reversed : (CategoryOrder lead)ᵒᵈ ≃o CategoryOrder order := flip.symm.trans labels
  let firstLabels := (firstSubdivision_dual_orderIso (CategoryOrder lead)).trans
    (barycentricOrderIso reversed)
  intro cover
  exact ThirteenExceptionalTenCoreMarkedSourceDenial24.denies lead (cover.of_homeomorph (lowerSetHomeomorph firstLabels))

#print axioms denies
end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial20
