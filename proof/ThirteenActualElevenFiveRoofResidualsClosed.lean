module

public import ThirteenElevenActualRoof5MaximalOrdinaryThreePadding00
public import ThirteenElevenActualRoof5MaximalOrdinaryThreeSourcePath00

@[expose] public section

namespace FiniteTopology.ThirteenActualElevenFiveRoofResidualsClosed

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

open ObstructionStructure ThirteenElevenActualRoof5MaximalOrdinaryThreePadding00
universe u

def rows : List Rows := seeds.toList

private def denials : List DenialModel := ThirteenElevenActualRoof5MaximalOrdinaryThreeSourcePath00.models

private def routes : List Route := markedRows.map
  (fun (width, row) => ⟨width, row, row, List.range width⟩)

private theorem exactKeys : Route.keys routes = markedRows := rfl

private theorem sourceRoutesChecked : routes.all (Route.check (DenialModel.keys denials)) = true := by
  decide +kernel

theorem excludes {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 13) (weak : IsWeakPoint x)
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {row : Rows} (listed : row ∈ rows) (order : StrictOrder 11 row)
    (names : CategoryOrder order ≃o t) : False := by
  let Q := {z : P // z ≠ x}
  have nonBeat : ¬ (UpBeat x ∨ DownBeat x) := by
    intro beat
    obtain ⟨equiv⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 1
    exact missing (first.of_homotopyEquiv equiv.symm)
  have seed : row ∈ seeds := Array.mem_def.mpr listed
  letI : Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin 11))
  have sizeT : Fintype.card t = 11 :=
    (Fintype.card_congr names.toEquiv).symm.trans (Fintype.card_fin 11)
  have qMin : t.card ≤ Fintype.card Q := Finset.card_le_univ t
  rw [← Fintype.card_coe t,sizeT] at qMin
  have qMax : Fintype.card Q ≤ 12 := by
    change Fintype.card {z : P // z ≠ x} ≤ 12
    simp only [Nat.card_eq_fintype_card] at small
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  let full : (Finset.univ : Finset Q) ≃o Q :=
    ⟨⟨Subtype.val,fun q => ⟨q,Finset.mem_univ q⟩,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  have finish {steps : Nat} {pool : Array Rows}
      (size : Fintype.card Q = 11 + steps)
      (certified : CheckedBeatRowStages 11 seeds steps pool)
      (observed : pool.all (markedCutCheck (11+steps) markedRows) = true) : False := by
    have actual : (Finset.univ : Finset Q).card = 11 + steps := by
      simpa only [Finset.card_univ] using size
    obtain ⟨candidate,present,rowOrder,⟨labels⟩⟩ :=
      path.exists_representative_of_checkedBeatStages certified actual seed order names
    have checkedAt := Array.all_eq_true'.mp observed candidate present
    rw [← exactKeys] at checkedAt
    exact markedCutCheck_contradicts weak nonBeat rigid first missing rowOrder
      (labels.trans full) denials sourceRoutesChecked checkedAt
  have sizes : Fintype.card Q = 11 ∨ Fintype.card Q = 12 := by omega
  rcases sizes with eleven | twelve
  · exact finish (steps := 0) eleven .done seedsChecked
  · exact finish (steps := 1) twelve stages rows1Checked

#print axioms excludes

end FiniteTopology.ThirteenActualElevenFiveRoofResidualsClosed
