module

public import FiniteTopologyLeastSuccessorMaskScreen
public import FiniteTopologyLSTallBeatFreeThreeAttachmentCoverage
import all FiniteTopologyLSWideRoofChunkCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee ObstructionStructure
universe u

def listScreen (base : Rows) (pairs : List (Fin 8 × Fin 8)) (targets : List Rows) : Bool :=
  (pairs.all fun p => up8 base p.1 p.2) &&
    scanLowerTriples 8 base (fun lower =>
      !(pairs.all (separates lower)) || targets.contains (maximalAttachmentRows 8 3 base lower))

theorem listScreen_eq (base : Rows) (pairs : List (Fin 8 × Fin 8)) (targets : List Rows) :
    listScreen base pairs targets = checkSeparatedRows base pairs targets := by
  simp only [listScreen,checkSeparatedRows,Std.HashSet.contains_ofList]

def Slice (base : Rows) (ok : Rows → Prop) : Prop :=
  ∀ (lower : Fin 3 → Nat), StrictOrder 8 base → BeatFreeMaximalAttachment 8 3 base lower →
    ∀ order : StrictOrder (8+3) (maximalAttachmentRows 8 3 base lower),
      NoBeat (CategoryOrder order) → ¬ HeightLEOne (CategoryOrder order) →
      ok (maximalAttachmentRows 8 3 base lower)

theorem slice_of_list {base : Rows} {pairs : List (Fin 8 × Fin 8)} {targets : List Rows}
    {ok : Rows → Prop} (checked : listScreen base pairs targets = true)
    (pass : ∀ r ∈ targets, ok r) : Slice base ok := by
  rw [listScreen_eq] at checked
  intro lower h valid order clean _
  exact pass _ (mem_checked_rows h valid order clean checked)

theorem slice_of_legacy {base : Rows} {targets : List Rows} {ok : Rows → Prop}
    (checked : allThreePairSupportedAttachments 8 base (fun r =>
      !(tallRow 11 r && cleanRow 11 r) || targets.contains r) = true)
    (pass : ∀ r ∈ targets, ok r) : Slice base ok := by
  intro lower h valid order clean tall
  have hit := allThreePairSupportedAttachments_of_attachment h valid _ checked
  rw [tallRow_of_not_heightLEOne order tall,cleanRow_of_noBeat order clean,
    Bool.and_true,Bool.not_true,Bool.false_or] at hit
  exact pass _ (List.contains_iff_mem.mp hit)

theorem covers_by_slices {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P]
    (size : Fintype.card P = 11) (top : (maxima P).card = 3)
    (connected : orderComponentCount P = 1) (clean : NoBeat P) (tall : ¬ HeightLEOne P)
    {roster : List Rows} (onList : ∃ s ∈ roster, ∃ h : StrictOrder 8 s, Nonempty (CategoryOrder h ≃o Base P))
    {ok : Rows → Prop} (all : ∀ s ∈ roster, Slice s ok) :
    ∃ r, ok r ∧ ∃ h : StrictOrder 11 r, Nonempty (CategoryOrder h ≃o P) := by
  obtain ⟨s,mem,h,⟨e⟩⟩ := onList
  obtain ⟨lower,valid,order,⟨labels⟩⟩ :=
    attach_at_prescribed_base (n := 8) (k := 3) size top (by decide) connected clean h e
  have noBeat := (noBeat_orderIso_iff labels).mpr clean
  have tallRows : ¬ HeightLEOne (CategoryOrder order) := by
    intro shallow
    apply tall
    intro a b c ab bc
    exact shallow (labels.symm.strictMono ab) (labels.symm.strictMono bc)
  exact ⟨_, all s mem lower h valid order noBeat tallRows, order, ⟨labels⟩⟩

#print axioms listScreen_eq
#print axioms slice_of_list
#print axioms slice_of_legacy
#print axioms covers_by_slices
end FiniteTopology.ExposedUpBeats
