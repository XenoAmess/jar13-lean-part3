module

public import FiniteTopologyLSCheckedPermutation
public import FiniteTopologyDuality
public import FiniteTopologyLSWeakDeletionSubdivisionMonotonicity
public import FiniteTopologyLSThirteenRoofOrientation

@[expose] public section

namespace FiniteTopology.ThirteenFirstCoverSourceDenial
open Topology ThirteenRoofOrientation

universe u

structure Model where
  width : Nat
  rows : Rows
  denies : ∀ order : StrictOrder width rows,
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2

structure Route where
  width : Nat
  observed : Rows
  certificate : Rows
  dual : Bool
  permutation : List Nat

def Route.checked (route : Route) : Bool :=
  checkedPermutation route.width
    (if route.dual then dualRows route.width route.certificate else route.certificate)
    route.observed route.permutation

theorem Route.denies (route : Route) (check : route.checked = true)
    (source : StrictOrder route.width route.observed) (proof : Model)
    (sameWidth : proof.width = route.width) (sameRows : proof.rows = route.certificate)
    (base : StrictOrder route.width route.certificate) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder source) 1)) 2 := by
  have den : ∀ order : StrictOrder route.width route.certificate,
      ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
    rw [← sameWidth, ← sameRows]
    exact proof.denies
  intro cover
  by_cases flip : route.dual = true
  · have checked : checkedPermutation route.width (dualRows route.width route.certificate)
        route.observed route.permutation = true := by simpa [Route.checked,flip] using check
    obtain ⟨labels⟩ := orderIso_of_checkedPermutation base.dualRows source checked
    let flipLabels : CategoryOrder base.dualRows ≃o (CategoryOrder base)ᵒᵈ := base.dualRowsOrderIso
    let reversed : (CategoryOrder base)ᵒᵈ ≃o CategoryOrder source := flipLabels.symm.trans labels
    let firstLabels := (firstSubdivision_dual_orderIso (CategoryOrder base)).trans (barycentricOrderIso reversed)
    exact den base (cover.of_homeomorph (lowerSetHomeomorph firstLabels))
  · have checked : checkedPermutation route.width route.certificate
        route.observed route.permutation = true := by
      simpa [Route.checked,Bool.eq_false_iff.mpr flip] using check
    obtain ⟨labels⟩ := orderIso_of_checkedPermutation base source checked
    exact den base (cover.of_homeomorph (lowerSetHomeomorph (iteratedSubdivision_congr labels 1)))

/-- First-cover denial for a certified source core also applies before any beat
deletions along its source path. -/
theorem denies_source_of_core {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P]
    {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    {n : Nat} {rows : Rows} (order : StrictOrder n rows) (labels : t ≃o CategoryOrder order)
    (denied : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2 := by
  let names : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val,fun p => ⟨p,Finset.mem_univ p⟩,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  obtain ⟨reduction⟩ := path.lowerSubdivisionHomotopyEquiv 1
  intro cover
  exact denied (((cover.of_homeomorph (lowerSetHomeomorph (iteratedSubdivision_congr names 1))).of_homotopyEquiv
    reduction.symm).of_homeomorph (lowerSetHomeomorph (iteratedSubdivision_congr labels 1).symm))

#print axioms Route.denies
#print axioms denies_source_of_core
end FiniteTopology.ThirteenFirstCoverSourceDenial
