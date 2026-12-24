module

public import FiniteTopologyDeepEightOrdinaryBeatPath
public import FiniteTopologyLSWeakDeletionTwoMiddleSharpBound
public import FiniteTopologyModernMarkedCatalogue
public import FiniteTopologyPaddedWeakRestoration
import all FiniteTopologyCategoryDepthSupport

@[expose] public section

namespace FiniteTopology.MarkedOrder.T11DeepSixFour

open Topology ObstructionStructure

private theorem ordinaryPath_of_beatDeletionPath {P : Type} [PartialOrder P] [DecidableEq P]
    {s t : Finset P} (path : BeatDeletionPath s t) : OrdinaryBeatPath s t := by
  induction path with
  | done s => exact .done s
  | step point beat _ rest => exact .step point beat rest

private theorem noBeat_of_iso {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (clean : NoBeat P) : NoBeat Q := by
  intro x
  exact ⟨fun up => (clean (e.symm x)).1 ((upBeat_iff_orderIso_apply e.symm x).mp up),
    fun down => (clean (e.symm x)).2 ((downBeat_iff_orderIso_apply e.symm x).mp down)⟩

private theorem single_deletion_of_card {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (size : Nat.card P = 11) {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    (core : NoBeat t) (width : Nat.card t = 10) :
    ∃ y : P, (UpBeat y ∨ DownBeat y) ∧ NoBeat {v : P // v ≠ y} := by
  let whole : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  have univCount : Fintype.card P = 11 := by simpa only [Nat.card_eq_fintype_card] using size
  have tCount : t.card = 10 := by simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using width
  cases path with
  | done => rw [Finset.card_univ, univCount] at tCount; omega
  | step x beat tail =>
    have equal : t = Finset.univ.erase x.val := by
      apply Finset.eq_of_subset_of_card_le (ordinaryPath_of_beatDeletionPath tail).subset
      simp [Finset.card_erase_of_mem x.property, univCount, tCount]
    subst t
    let erased : (Finset.univ.erase x.val : Finset P) ≃o {v : P // v ≠ x.val} :=
      ⟨⟨fun v => ⟨v.val, (Finset.mem_erase.mp v.property).1⟩,
        fun v => ⟨v.val, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ v.val⟩⟩,
        fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
    exact ⟨x.val, ((upBeat_iff_orderIso_apply whole x).or
      (downBeat_iff_orderIso_apply whole x)).mp beat, noBeat_of_iso erased core⟩

/-- A beat-free connected order with a deep ordinary-six profile has at least nine points. -/
theorem nine_le_card_of_noBeat_deep_six {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (clean : NoBeat P) (connected : orderComponentCount P = 1)
    (profile : OrderCategoryDepthAt P 2 2 6 2) : 9 ≤ Nat.card P := by
  classical
  have maxCount : 6 ≤ (maxima P).card :=
    Nat.le_of_not_gt (fun small => profile.1.2 _ small categoricalCover_by_maximal_downsets)
  have cardMax := Finset.card_le_univ (maxima P)
  let _ : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨base⟩ : Nonempty P := inferInstance
  have paths := (orderComponentCount_eq_one_iff_connected base).mp connected
  have noIsolated := nontrivial_connected_no_isolated base paths
  have minCount := deep_noBeat_minima_ge_three clean noIsolated
    (firstCoverDenied_of_stable_depth_two profile)
  have total := card_levels_without_isolated noIsolated
  rw [Nat.card_eq_fintype_card]
  omega

/-- Eleven-point deep ordinary-six sources reduce to a nine-point or a ten-point
ordinary core for a strict drop below ordinary five. -/
theorem eleven_deep_six_target_floor_of_core_floors
    (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point]
    (size : Nat.card M.Point = 11) {b j : Nat}
    (actual : HasAtlasProfile M 6 2 b j)
    (nineCore : ∀ {t : Finset M.Point}, BeatDeletionPath Finset.univ t →
      NoBeat t → Nat.card t = 9 → orderComponentCount t = 1 →
      OrderCategoryDepthAt t 2 2 6 2 → 5 ≤ b)
    (tenCore : ∀ y : M.Point, (UpBeat y ∨ DownBeat y) →
      NoBeat {v : M.Point // v ≠ y} → Nat.card {v : M.Point // v ≠ y} = 10 →
      orderComponentCount {v : M.Point // v ≠ y} = 1 →
      OrderCategoryDepthAt {v : M.Point // v ≠ y} 2 2 6 2 → 5 ≤ b) :
    5 ≤ b := by
  classical
  obtain ⟨_, _, connected, endpoints⟩ := actual
  obtain ⟨weak, before, after⟩ := endpoints.holds
  obtain ⟨t, core, path⟩ := exists_beatCorePath (Finset.univ : Finset M.Point)
  let whole : (Finset.univ : Finset M.Point) ≃o M.Point :=
    ⟨⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  have transport := ordinaryPath_of_beatDeletionPath path
  have carried := transport.profile (before.of_orderIso whole)
  have linked := transport.components.symm.trans ((orderComponentCount_congr whole).trans connected)
  have low := nine_le_card_of_noBeat_deep_six core linked carried
  have high : Nat.card t ≤ 11 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, ← size, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ t
  have alternatives : Nat.card t = 9 ∨ Nat.card t = 10 ∨ Nat.card t = 11 := by omega
  rcases alternatives with nine | ten | fullSize
  · exact nineCore path core nine linked carried
  · obtain ⟨y, beat, clean⟩ := single_deletion_of_card size path core ten
    have width : Nat.card {v : M.Point // v ≠ y} = 10 := by
      simp only [Nat.card_eq_fintype_card, ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      rw [Nat.card_eq_fintype_card] at size
      omega
    exact tenCore y beat clean width ((orderComponentCount_beatFold beat).symm.trans connected)
      ((orderCategoryDepthAt_iff_of_beatDeletion beat).mp before)
  · have full : t = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, size, fullSize]
    subst t
    let _ : Nontrivial M.Point := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have initial := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
    have outcome := ordinary_le_target_succ_of_noBeat_weak_add_five (noBeat_of_iso whole core)
      initial (by decide) size.le before.1 weak after.1.1
    omega

#print axioms nine_le_card_of_noBeat_deep_six
#print axioms eleven_deep_six_target_floor_of_core_floors

end FiniteTopology.MarkedOrder.T11DeepSixFour
