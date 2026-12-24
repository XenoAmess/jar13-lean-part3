module

public import FiniteTopologyR865ExceptionalTenThroughTwelveMarkedRosters
public import ThirteenExceptionalTenCoreMarkedSourceDenial00
public import ThirteenExceptionalTenCoreMarkedSourceDenial01

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts

open Topology ObstructionStructure ThirteenExceptionalTenCoreMarkCheck ThirteenExceptionalTenCorePadding

universe u

def throughTwelveModels : List DenialModel :=
  [⟨12, ThirteenExceptionalTenCoreMarkedSourceDenial00.rows,
      ThirteenExceptionalTenCoreMarkedSourceDenial00.denies⟩,
   ⟨12, ThirteenExceptionalTenCoreMarkedSourceDenial01.rows,
      ThirteenExceptionalTenCoreMarkedSourceDenial01.denies⟩]

theorem throughTwelveRoutesChecked :
    throughTwelveRoutes.all (Route.check (DenialModel.keys throughTwelveModels)) = true := by
  decide +kernel

/-- An actual rigid first-cover loss on at most twelve points cannot have the
original exceptional ten-point survivor core. -/
theorem original_exceptional_ten_rigid_padding_ruled_out_through_twelve
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 12) (weak : IsWeakPoint x)
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} 2 2 4 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {order : StrictOrder 10 [896,1008,1008,1008,0,896,896,0,0,0]}
    (labels : CategoryOrder order ≃o t) : False := by
  let Q := {z : P // z ≠ x}
  have missing : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision Q 1)) 2 := by
    intro cover
    obtain ⟨_, _, stable, depth⟩ := after
    have bound := (leastStableSubdivisionDepth_le_iff stable 1).mpr ⟨cover, stable.2 1⟩
    rw [depth] at bound
    omega
  have nonBeat : ¬ (UpBeat x ∨ DownBeat x) := by
    intro beat
    obtain ⟨equiv⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 1
    exact missing (first.of_homotopyEquiv equiv.symm)
  letI : Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin 10))
  have seedSize : Fintype.card t = 10 :=
    (Fintype.card_congr labels.toEquiv).symm.trans (Fintype.card_fin 10)
  have qMin : t.card ≤ Fintype.card Q := Finset.card_le_univ t
  rw [← Fintype.card_coe t, seedSize] at qMin
  have qMax : Fintype.card Q ≤ 11 := by
    change Fintype.card {z : P // z ≠ x} ≤ 11
    simp only [Nat.card_eq_fintype_card] at small
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  let full : (Finset.univ : Finset Q) ≃o Q :=
    ⟨⟨Subtype.val, fun q => ⟨q, Finset.mem_univ q⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  have finish {steps : Nat} {models : Array Rows}
      (size : Fintype.card Q = 10 + steps)
      (checkedSteps : CheckedBeatRowStages 10 seeds steps models)
      (checkedMarks : models.all (markedCutCheck (10 + steps) (Route.keys throughTwelveRoutes)) = true) :
      False := by
    have seedPresent : [896,1008,1008,1008,0,896,896,0,0,0] ∈ seeds := by
      rw [seeds]
      exact Array.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
    have sizeFull : (Finset.univ : Finset Q).card = 10 + steps := by
      simpa only [Finset.card_univ] using size
    obtain ⟨row, present, rowOrder, ⟨names⟩⟩ :=
      path.exists_representative_of_checkedBeatStages checkedSteps sizeFull seedPresent order labels
    exact markedCutCheck_contradicts weak nonBeat rigid first missing rowOrder (names.trans full)
      throughTwelveModels throughTwelveRoutesChecked (Array.all_eq_true'.mp checkedMarks row present)
  have sizes : Fintype.card Q = 10 ∨ Fintype.card Q = 11 := by omega
  rcases sizes with ten | eleven
  · exact finish (steps := 0) ten .done seedsMarkedCheckedThroughTwelve
  · exact finish (steps := 1) eleven stages1 rows1MarkedCheckedThroughTwelve

#print axioms throughTwelveRoutesChecked
#print axioms original_exceptional_ten_rigid_padding_ruled_out_through_twelve

end FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts