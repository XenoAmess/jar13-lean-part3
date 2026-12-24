module

public import FiniteTopologyLSBeatRowStages
public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck
public import FiniteTopologyLSWeakDeletionOrdinaryExtremal

@[expose] public section

namespace FiniteTopology.MarkedCutStages

open Topology ThirteenExceptionalTenCoreMarkCheck
universe u

/-- A family of checked stages rules out a rigid first-cover loss for every
source within the indicated size bound. The model and route lists may be
chosen separately for each possible number of beat deletions. -/
theorem excludes_of_stages {n k : Nat} {seeds : Array Rows}
    (checked : ∀ j ≤ k, ∃ (pool : Array Rows) (models : List DenialModel)
        (routes : List Route), CheckedBeatRowStages n seeds j pool ∧
        routes.all (Route.check (DenialModel.keys models)) = true ∧
        pool.all (markedCutCheck (n + j) (Route.keys routes)) = true)
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ n + k + 1) (weak : IsWeakPoint x)
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {row : Rows} (seed : row ∈ seeds) (order : StrictOrder n row)
    (names : CategoryOrder order ≃o t) : False := by
  let Q := {z : P // z ≠ x}
  have nonBeat : ¬ (UpBeat x ∨ DownBeat x) := by
    intro beat
    obtain ⟨equiv⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 1
    exact missing (first.of_homotopyEquiv equiv.symm)
  let _ : Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin n))
  have sizeT : Fintype.card t = n :=
    (Fintype.card_congr names.toEquiv).symm.trans (Fintype.card_fin n)
  have qMin : t.card ≤ Fintype.card Q := Finset.card_le_univ t
  rw [← Fintype.card_coe t, sizeT] at qMin
  have qMax : Fintype.card Q ≤ n + k := by
    change Fintype.card {z : P // z ≠ x} ≤ n + k
    have one := deletedCard_add_one x
    rw [Nat.card_eq_fintype_card] at one
    omega
  let j := Fintype.card Q - n
  obtain ⟨pool, models, routes, stages, valid, observed⟩ := checked j (by unfold j; omega)
  have actual : (Finset.univ : Finset Q).card = n + j := by
    rw [Finset.card_univ]
    unfold j
    omega
  let full : (Finset.univ : Finset Q) ≃o Q :=
    ⟨⟨Subtype.val, fun q => ⟨q, Finset.mem_univ q⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  obtain ⟨candidate, present, rowOrder, ⟨labels⟩⟩ :=
    path.exists_representative_of_checkedBeatStages stages actual seed order names
  exact markedCutCheck_contradicts weak nonBeat rigid first missing rowOrder
    (labels.trans full) models valid (Array.all_eq_true'.mp observed candidate present)

#print axioms excludes_of_stages
end FiniteTopology.MarkedCutStages
