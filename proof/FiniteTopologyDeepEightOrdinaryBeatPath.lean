module

public import FiniteTopologyDeepEightBeatFreeNormalForm

@[expose] public section

namespace FiniteTopology

open Topology ObstructionStructure

/-- A sequence of ordinary beat deletions on induced orders of a fixed finite poset. -/
inductive OrdinaryBeatPath {P : Type*} [PartialOrder P] [DecidableEq P] :
    Finset P → Finset P → Prop
  | done (s : Finset P) : OrdinaryBeatPath s s
  | step {s t : Finset P} (p : s) (beat : UpBeat p ∨ DownBeat p)
      (tail : OrdinaryBeatPath (s.erase p.val) t) : OrdinaryBeatPath s t

theorem OrdinaryBeatPath.subset {P : Type*} [PartialOrder P] [DecidableEq P]
    {s t : Finset P} (path : OrdinaryBeatPath s t) : t ⊆ s := by
  induction path with
  | done => exact fun _ h => h
  | step p _ _ ih => exact ih.trans (Finset.erase_subset _ _)

theorem exists_ordinary_beat_core {P : Type*} [PartialOrder P] [DecidableEq P] (s : Finset P) :
    ∃ t : Finset P, NoBeat t ∧ OrdinaryBeatPath s t := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases noBeat : NoBeat s
    · exact ⟨s, noBeat, .done s⟩
    · simp only [NoBeat, not_forall, not_and_or, not_not] at noBeat
      obtain ⟨x, beat⟩ := noBeat
      obtain ⟨t, h, rest⟩ := ih (s.erase x.val) (Finset.erase_ssubset x.property)
      exact ⟨t, h, .step x beat rest⟩

theorem OrdinaryBeatPath.profile {P : Type*} [PartialOrder P] [DecidableEq P]
    {s t : Finset P} (path : OrdinaryBeatPath s t) {w sCat a j : Nat}
    (profile : OrderCategoryDepthAt s w sCat a j) : OrderCategoryDepthAt t w sCat a j := by
  classical
  induction path with
  | done => exact profile
  | step p beat _ ih =>
    have after := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp profile
    exact ih (after.of_orderIso (eraseSubtypeOrderIso p).symm)

theorem OrdinaryBeatPath.components {P : Type*} [PartialOrder P] [DecidableEq P]
    {s t : Finset P} (path : OrdinaryBeatPath s t) :
    orderComponentCount s = orderComponentCount t := by
  induction path with
  | done => rfl
  | step p beat _ ih =>
    exact (orderComponentCount_beatFold beat).trans
      ((orderComponentCount_congr (eraseSubtypeOrderIso p)).trans ih)

/-- A connected deep ordinary-eight profile requires at least eleven
points even before passing to its ordinary beat core. -/
theorem deep_ordinary_eight_size_floor {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (connected : orderComponentCount P = 1) (profile : OrderCategoryDepthAt P 2 2 8 2) :
    11 ≤ Fintype.card P := by
  classical
  let full : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val, fun y => ⟨y, Finset.mem_univ y⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  obtain ⟨t, core, path⟩ := exists_ordinary_beat_core (Finset.univ : Finset P)
  have carried := path.profile (profile.of_orderIso full)
  have linked : orderComponentCount t = 1 :=
    path.components.symm.trans ((orderComponentCount_congr full).trans connected)
  have maxs : 8 ≤ (maxima t).card :=
    Nat.le_of_not_gt (fun small => carried.1.2 _ small categoricalCover_by_maximal_downsets)
  have cardMax := Finset.card_le_univ (maxima t)
  have notTrivial : 1 < Fintype.card (↥t) := by omega
  letI : Nontrivial (↥t) := Fintype.one_lt_card_iff_nontrivial.mp notTrivial
  obtain ⟨base⟩ : Nonempty (↥t) := inferInstance
  have conn := (orderComponentCount_eq_one_iff_connected base).mp linked
  have noIso := nontrivial_connected_no_isolated base conn
  have minCount := deep_noBeat_minima_ge_three core noIso (firstCoverDenied_of_stable_depth_two carried)
  have total := card_levels_without_isolated noIso
  have bound : Fintype.card (↥t) ≤ Fintype.card P := (Fintype.card_coe t).trans_le (Finset.card_le_univ t)
  omega

#print axioms exists_ordinary_beat_core
#print axioms OrdinaryBeatPath.profile
#print axioms OrdinaryBeatPath.components
#print axioms deep_ordinary_eight_size_floor

end FiniteTopology