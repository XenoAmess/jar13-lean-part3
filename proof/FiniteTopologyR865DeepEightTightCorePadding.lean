module

public import FiniteTopologyDeepEightOrdinaryBeatPath
public import FiniteTopologyDeepEightElevenPointModel
public import FiniteTopologyDeepEightElevenSeedForms
public import FiniteTopologyBeatReduction
public import FiniteTopologyWeakRestorationEnumeration

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightDeep

open Topology ObstructionStructure DeepEightSeedForms

private theorem ordinary_path_of_beat_path {P : Type*} [PartialOrder P] [DecidableEq P]
    {s t : Finset P} (path : BeatDeletionPath s t) : OrdinaryBeatPath s t := by
  induction path with
  | done s => exact .done s
  | step point beat tail ih => exact .step point beat ih

/-- The eleven-point core of any connected deep ordinary-eight source is one of
the four old degree-five through degree-eight seeds, independent of its marked deletion. -/
theorem original_deep_eight_eleven_core_seed {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {t : Finset P} (path : BeatDeletionPath Finset.univ t) (terminal : NoBeat t)
    (width : t.card = 11) (connected : orderComponentCount P = 1)
    (before : OrderCategoryDepthAt P 2 2 8 2) :
    ∃ r, 5 ≤ r ∧ r ≤ 8 ∧ ∃ order : StrictOrder 11 (rowsForSeed 8 r),
      Nonempty (CategoryOrder order ≃o t) := by
  classical
  let univIso : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  have route := ordinary_path_of_beat_path path
  have endpoint := route.profile (before.of_orderIso univIso)
  have conn := route.components.symm.trans ((orderComponentCount_congr univIso).trans connected)
  have card : Fintype.card t = 11 := (Fintype.card_coe t).trans width
  letI : Nontrivial t := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨base⟩ : Nonempty t := inferInstance
  have noIsolated := nontrivial_connected_no_isolated base
    ((orderComponentCount_eq_one_iff_connected base).mp conn)
  have failed := firstCoverDenied_of_stable_depth_two endpoint
  obtain ⟨r, low, high, ⟨model⟩⟩ :=
    eleven_point_deep_eight_is_extremal t terminal noIsolated endpoint.1 card failed
  let seed := orderCheck_sound (seedRowsChecked r high).1
  let labels := (seedOrderIso seed (seedRowsChecked r high).2).symm.trans model.symm
  have atLeastFive : 5 ≤ r := by
    by_contra! small
    have first := seed_not_deep_below_five low (by omega) seed
    exact failed (first.of_homeomorph (lowerSetHomeomorph (barycentricOrderIso labels.symm)))
  exact ⟨r, atLeastFive, high, seed, ⟨labels⟩⟩

/-- The original two-insertion bank covers the actual marked source without
assuming that the survivor has ordinary category eight. -/
theorem original_deep_eight_two_padding_source {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (size : Nat.card P = 13) {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    (terminal : NoBeat t) (width : t.card = 11) (connected : orderComponentCount P = 1)
    (before : OrderCategoryDepthAt P 2 2 8 2) (marked : P) :
    ∃ r, 5 ≤ r ∧ r ≤ 8 ∧ ∃ row ∈ beatPaddingRows 11 (rowsForSeed 8 r) 2,
      ∃ order : StrictOrder 13 row, ∃ x : CategoryOrder order,
        ∃ label : CategoryOrder order ≃o P, label x = marked := by
  obtain ⟨r, low, high, seed, ⟨labels⟩⟩ :=
    original_deep_eight_eleven_core_seed path terminal width connected before
  obtain ⟨n, row, order, descriptors, original, ⟨iso⟩⟩ := path.encode seed labels
  let univIso : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  let result := iso.trans univIso
  have actual : n = 13 := by
    have card := Nat.card_congr result.toEquiv
    change Nat.card (Fin n) = Nat.card P at card
    have finiteCard : Nat.card (Fin n) = n := by simp
    exact finiteCard.symm.trans (card.trans size)
  subst n
  have length : descriptors.length = 2 := by
    have count := original.length
    omega
  have grown := original.mem_beatPaddingRows
  rw [length] at grown
  exact ⟨r, low, high, row, grown, order, result.symm marked, result, result.apply_symm_apply marked⟩

#print axioms original_deep_eight_eleven_core_seed
#print axioms original_deep_eight_two_padding_source

end FiniteTopology.WeakTwoThirteenEightDeep
