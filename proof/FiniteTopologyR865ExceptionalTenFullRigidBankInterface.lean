module

public import FiniteTopologyR865ExceptionalTenThroughTwelveRigidityClosed
public import ThirteenExceptionalTenCorePaddingStage2

public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts

open Topology ObstructionStructure ThirteenExceptionalTenCoreMarkCheck ThirteenExceptionalTenCorePadding

universe u

/-- Extend the verified narrow rejection by checking the old second padding
bank under the original marked routes. -/
theorem original_exceptional_ten_rigid_padding_ruled_out_of_full_bank
    (models : List DenialModel)
    (routesChecked : routes.all (Route.check (DenialModel.keys models)) = true)
    (secondPaddingChecked : rows2.all (markedCutCheck 12 (Route.keys routes)) = true)
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 13) (weak : IsWeakPoint x)
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} 2 2 4 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {order : StrictOrder 10 [896,1008,1008,1008,0,896,896,0,0,0]}
    (labels : CategoryOrder order ≃o t) : False := by
  by_cases smaller : Nat.card P ≤ 12
  · exact original_exceptional_ten_rigid_padding_ruled_out_through_twelve
      smaller weak rigid first after path labels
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
  have survivorSize : (Finset.univ : Finset Q).card = 10 + 2 := by
    rw [Finset.card_univ]
    change Fintype.card {z : P // z ≠ x} = 10 + 2
    simp only [Nat.card_eq_fintype_card] at small smaller
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  have seedPresent : [896,1008,1008,1008,0,896,896,0,0,0] ∈ seeds := by
    rw [seeds]
    exact Array.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  obtain ⟨row, present, rowOrder, ⟨names⟩⟩ :=
    path.exists_representative_of_checkedBeatStages stages2 survivorSize seedPresent order labels
  let full : (Finset.univ : Finset Q) ≃o Q :=
    ⟨⟨Subtype.val, fun q => ⟨q, Finset.mem_univ q⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  exact markedCutCheck_contradicts weak nonBeat rigid first missing rowOrder (names.trans full)
    models routesChecked (Array.all_eq_true'.mp secondPaddingChecked row present)

#print axioms original_exceptional_ten_rigid_padding_ruled_out_of_full_bank

end FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts
