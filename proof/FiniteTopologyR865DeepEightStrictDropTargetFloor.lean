module

public import FiniteTopologyR865DeepEightElevenPointCoreTargetFloor
public import FiniteTopologyLSWeakDeletionTwoMiddleSharpBound
import all FiniteTopologyCategoryDepthSupport

@[expose] public section
namespace FiniteTopology.WeakTwoThirteenEightDeep
open MarkedOrder Topology ObstructionStructure WeakTwoBlockDrop

private theorem asOrdinary {P : Type*} [PartialOrder P] [DecidableEq P]
    {s t : Finset P} (path : BeatDeletionPath s t) : OrdinaryBeatPath s t := by
  induction path with
  | done s => exact .done s
  | step point beat tail ih => exact .step point beat ih

private theorem transfer_noBeat {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (none : NoBeat P) : NoBeat Q := by
  intro q
  obtain ⟨notUp, notDown⟩ := none (e.symm q)
  exact ⟨fun up => notUp ((upBeat_iff_orderIso_apply e.symm q).mp up),
    fun down => notDown ((downBeat_iff_orderIso_apply e.symm q).mp down)⟩

/-- The original terminal-core decomposition leaves only the twelve-point
ordinary core to be discharged. -/
theorem target_floor_of_twelve_point_core_bound
    (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point]
    (size : Nat.card M.Point = 13) {b j : Nat} (lower : b < 8)
    (actual : HasAtlasProfile M 8 2 b j)
    (twelveCore : ∀ {t : Finset M.Point}, NoBeat t →
      BeatDeletionPath Finset.univ t → Nat.card t = 12 → 5 ≤ b) :
    5 ≤ b := by
  classical
  obtain ⟨points, survivor, connected, endpoints⟩ := actual
  obtain ⟨weak, before, after⟩ := endpoints.holds
  obtain ⟨t, core, path⟩ := exists_beatCorePath (Finset.univ : Finset M.Point)
  let whole : (Finset.univ : Finset M.Point) ≃o M.Point :=
    ⟨⟨Subtype.val, fun y => ⟨y, Finset.mem_univ y⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  let ordinaryPath := asOrdinary path
  have endpoint := ordinaryPath.profile (before.of_orderIso whole)
  have linked := ordinaryPath.components.symm.trans ((orderComponentCount_congr whole).trans connected)
  have initial := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  have boundedBelow : 11 ≤ Nat.card t := by
    simpa only [Nat.card_eq_fintype_card] using deep_ordinary_eight_size_floor linked endpoint
  have boundedAbove : Nat.card t ≤ 13 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, ← size, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have shapes : Nat.card t = 11 ∨ Nat.card t = 12 ∨ Nat.card t = 13 := by omega
  rcases shapes with minimal | single | fullSize
  · have width : t.card = 11 := (Nat.card_eq_fintype_card.trans (Fintype.card_coe t)).symm.trans minimal
    exact target_floor_of_original_eleven_point_core M size path core width lower
      ⟨points, survivor, connected, endpoints⟩
  · exact twelveCore core path single
  · have full : t = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, size, fullSize]
    subst t
    letI : Nontrivial M.Point := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have outcome := ordinary_le_target_succ_of_noBeat_weak_add_five (transfer_noBeat whole core)
      initial (by decide) size.le before.1 weak after.1.1
    omega

#print axioms target_floor_of_twelve_point_core_bound

end FiniteTopology.WeakTwoThirteenEightDeep
