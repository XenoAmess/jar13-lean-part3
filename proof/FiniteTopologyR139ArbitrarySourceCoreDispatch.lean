module

public import FiniteTopologyModernThirteenDeepSevenSourceGeometryAllSurvivors
public import FiniteTopologyPaddedWeakRestoration
public import FiniteTopologyR139MarkedProfilePadding

@[expose] public section

namespace FiniteTopology.R139

open Topology MarkedOrder
open MarkedOrder.ThirteenDeepSevenSourceGeometry

set_option linter.style.haveILetI false

private theorem to_archived_beat_path {P : Type} [PartialOrder P] [DecidableEq P]
    {s t : Finset P} (path : OrdinaryBeatPath s t) : BeatDeletionPath s t := by
  induction path with
  | done source => exact .done source
  | step x beat _ tail => exact .step x beat tail

/-- Dispatch every actual thirteen-point source of this profile to its ordinary
core size. The smaller source sizes follow from marked padding. -/
theorem thirteen_point_floor_of_ordinary_core_strata (M : MarkedOrder.{0})
    [Fintype M.Point] [DecidableEq M.Point] {b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M 7 2 b j)
    (zero : NoBeat M.Point → 4 ≤ b)
    (one : ∀ p : M.Point, (UpBeat p ∨ DownBeat p) → NoBeat {q : M.Point // q ≠ p} → 4 ≤ b)
    (two : ∀ (t : Finset M.Point), NoBeat t → BeatDeletionPath Finset.univ t →
      Nat.card t = 11 → 4 ≤ b)
    (three : ∀ (t : Finset M.Point), NoBeat t → BeatDeletionPath Finset.univ t →
      Nat.card t = 10 → 4 ≤ b) : 4 ≤ b := by
  classical
  have fullSize : Fintype.card M.Point = 13 := Nat.card_eq_fintype_card.symm.trans size
  obtain ⟨t,clean,path,_,_,lower,upper,_⟩ := ordinary_core_range M fullSize actual
  have count : Nat.card t = t.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe t)
  have sizes : t.card = 10 ∨ t.card = 11 ∨ t.card = 12 ∨ t.card = 13 := by
    rw [Fintype.card_coe] at lower upper
    omega
  let whole : (Finset.univ : Finset M.Point) ≃o M.Point :=
    ⟨⟨Subtype.val, fun p => ⟨p, Finset.mem_univ p⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  rcases sizes with ten | eleven | twelve | thirteen
  · exact three t clean (to_archived_beat_path path) (count.trans ten)
  · exact two t clean (to_archived_beat_path path) (count.trans eleven)
  · cases path with
    | done => simp [Finset.card_univ, fullSize] at twelve
    | step point first rest =>
      have stepSize : (Finset.univ.erase point.val : Finset M.Point).card = 12 := by
        rw [Finset.card_erase_of_mem point.property, Finset.card_univ, fullSize]
      have coreOnly : t = (Finset.univ.erase point.val : Finset M.Point) :=
        Finset.eq_of_subset_of_card_le (to_archived_beat_path rest).subset (by omega)
      have beat : UpBeat point.val ∨ DownBeat point.val := by
        rcases first with ⟨top, below, least⟩ | ⟨bottom, above, greatest⟩
        · exact Or.inl ⟨top.val,below,fun q h => least ⟨q,Finset.mem_univ q⟩ h⟩
        · exact Or.inr ⟨bottom.val,above,fun q h => greatest ⟨q,Finset.mem_univ q⟩ h⟩
      let drop : (Finset.univ.erase point.val : Finset M.Point) ≃o {q : M.Point // q ≠ point.val} :=
        ⟨Equiv.subtypeEquivRight (fun q => by simp), Iff.rfl⟩
      rw [coreOnly] at clean
      exact one point.val beat ((noBeat_orderIso_iff drop).mp clean)
  · have same : t = (Finset.univ : Finset M.Point) :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ t) (by simp [Finset.card_univ, fullSize, thirteen])
    rw [same] at clean
    exact zero ((noBeat_orderIso_iff whole).mp clean)

theorem through_thirteen_floor_of_exact_thirteen
    (exactFloor : ∀ M : MarkedOrder.{0}, Nat.card M.Point = 13 →
      ∀ {b j : Nat}, HasAtlasProfile M 7 2 b j → 4 ≤ b)
    (M : MarkedOrder.{0}) {b j : Nat} (cap : Nat.card M.Point ≤ 13)
    (actual : HasAtlasProfile M 7 2 b j) : 4 ≤ b := by
  obtain ⟨extended, size, extensions⟩ := exists_atlas_profile_at_cap M cap actual
  exact exactFloor extended size extensions

#print axioms thirteen_point_floor_of_ordinary_core_strata
#print axioms through_thirteen_floor_of_exact_thirteen

end FiniteTopology.R139
