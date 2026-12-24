module

public import FiniteTopologyLSWeakDeletionUntouchedBeatCore
public import FiniteTopologyLSWeakDeletionMaximalOrdinaryDrop
import all FiniteTopologyLSWeakDeletionUntouchedBeatCore
import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option maxHeartbeats 1800000

/-! A retracted order survives a deletion when an extreme core point can
be replaced by a point farther out on the same side. -/

namespace FiniteTopology

open Topology
open private cover_of_order_retract from FiniteTopologyLSWeakDeletionUntouchedBeatCore

theorem categoricalCover_of_retraction_with_replacement
    {P Q : Type*} [PartialOrder P] [DecidableEq P] [PartialOrder Q]
    (i : P →o Q) (r : Q →o P) (fixed : ∀ z, r (i z) = z)
    (x : P) (y : Q) (different : y ≠ i x) (sameImage : r y = x)
    (lower : ∀ z, z < x → i z ≤ y) (upper : ∀ z, x < z → y ≤ i z)
    {b : Nat} (after : HasCategoricalOpenCover (WithLowerSet {q : Q // q ≠ i x}) b) :
    HasCategoricalOpenCover (WithLowerSet P) b := by
  have injective : Function.Injective i := Function.LeftInverse.injective fixed
  let replace (z : P) : {q : Q // q ≠ i x} :=
    if hit : z = x then ⟨y, different⟩ else ⟨i z, fun eq => hit (injective eq)⟩
  have monotoneReplace : Monotone replace := by
    intro a c ac
    by_cases ha : a = x
    · subst a
      by_cases hc : c = x
      · subst c
        exact le_rfl
      · have strict : x < c := lt_of_le_of_ne ac (Ne.symm hc)
        simp only [replace, dite_eq_left rfl, dite_eq_right hc]; exact upper c strict
    · by_cases hc : c = x
      · subst c
        have strict : a < x := lt_of_le_of_ne ac ha
        simp only [replace, dite_eq_left rfl, dite_eq_right ha]; exact lower a strict
      · simp only [replace, dite_eq_right ha, dite_eq_right hc]; exact i.monotone ac
  let lift : P →o {q : Q // q ≠ i x} := ⟨replace, monotoneReplace⟩
  let pull : {q : Q // q ≠ i x} →o P := ⟨fun q => r q.val, fun _ _ rel => r.monotone rel⟩
  apply cover_of_order_retract lift pull _ after
  intro z
  by_cases hz : z = x
  · subst z
    simp [lift, pull, replace]; exact sameImage
  · simp [lift, pull, replace, hz]; exact fixed z

private theorem BeatDeletionPath.exists_orderRetraction_of_univ
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {t : Finset P} (path : BeatDeletionPath Finset.univ t) :
    ∃ r : P →o t, ∀ z : t, r z.val = z := by
  obtain ⟨⟨r, fixed⟩, _⟩ := path.orderRetraction_and_lowerHomotopy
  let insert : P →o (Finset.univ : Finset P) :=
    ⟨fun z => ⟨z, Finset.mem_univ z⟩, fun _ _ rel => rel⟩
  exact ⟨r.comp insert, fun z => Subtype.ext (fixed (insert z.val) z.property)⟩

/-- When a core maximum has a strict successor in the ambient order, that
successor furnishes an order-retract copy of the entire core in the survivor. -/
theorem BeatDeletionPath.cover_of_core_maximal_mark_with_upper
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    (x : t) (maximal : IsMax x) {y : P} (strict : x.val < y)
    {b : Nat} (after : HasCategoricalOpenCover (WithLowerSet {q : P // q ≠ x.val}) b) :
    HasCategoricalOpenCover (WithLowerSet t) b := by
  obtain ⟨r, fixed⟩ := path.exists_orderRetraction_of_univ
  let i : t →o P := ⟨Subtype.val, fun _ _ rel => rel⟩
  have image : r y = x := by
    have above : x ≤ r y := by simpa only [fixed x] using r.monotone strict.le
    exact (maximal.eq_of_le above).symm
  exact categoricalCover_of_retraction_with_replacement i r fixed x y strict.ne.symm image
    (fun z below => (i.monotone below.le).trans strict.le)
    (fun z above => ((not_le_of_gt above) (maximal above.le)).elim) after

/-- Dually, a strict predecessor of a core minimum replaces that minimum. -/
theorem BeatDeletionPath.cover_of_core_minimal_mark_with_lower
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    (x : t) (minimal : IsMin x) {y : P} (strict : y < x.val)
    {b : Nat} (after : HasCategoricalOpenCover (WithLowerSet {q : P // q ≠ x.val}) b) :
    HasCategoricalOpenCover (WithLowerSet t) b := by
  obtain ⟨r, fixed⟩ := path.exists_orderRetraction_of_univ
  let i : t →o P := ⟨Subtype.val, fun _ _ rel => rel⟩
  have image : r y = x := by
    have below : r y ≤ x := by simpa only [fixed x] using r.monotone strict.le
    exact minimal.eq_of_le below
  exact categoricalCover_of_retraction_with_replacement i r fixed x y strict.ne image
    (fun z below => ((not_le_of_gt below) (minimal below.le)).elim)
    (fun z above => strict.le.trans (i.monotone above.le)) after

private theorem BeatDeletionPath.cover_of_terminal_cover
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet t) b) :
    HasCategoricalOpenCover (WithLowerSet P) b := by
  let whole : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val, fun q => ⟨q, Finset.mem_univ q⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  obtain ⟨eqv⟩ := path.orderRetraction_and_lowerHomotopy.2
  exact (cover.of_homotopyEquiv eqv).of_homeomorph (lowerSetHomeomorph whole.symm)

/-- A maximal mark in any beat-deletion core costs at most one chart when
deleted from the ambient order, for every ambient ordinary category. -/
theorem BeatDeletionPath.ordinary_le_succ_of_core_maximal_mark
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    (x : t) (maximal : IsMax x) {a b : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {q : P // q ≠ x.val}) b) :
    a ≤ b + 1 := by
  by_cases globalMax : IsMax x.val
  · exact ordinary_le_succ_of_maximal_deletion globalMax before after
  · obtain ⟨y, strict⟩ := not_isMax_iff.mp globalMax
    have onCore := path.cover_of_core_maximal_mark_with_upper x maximal strict after
    have onSource := path.cover_of_terminal_cover onCore
    by_contra! small
    exact before.2 b (by omega) onSource

/-- A drop by at least two leaves only middle core marks or minima of
the original space. No cardinality or weak-point hypothesis is required. -/
theorem BeatDeletionPath.core_mark_is_middle_or_ambient_minimal_of_drop
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    (x : t) {a b : Nat} (gap : b + 1 < a)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {q : P // q ≠ x.val}) b) :
    ¬ IsMax x ∧ (¬ IsMin x ∨ IsMin x.val) := by
  refine ⟨fun top => (not_le_of_gt gap) (path.ordinary_le_succ_of_core_maximal_mark x top before after), ?_⟩
  by_cases minimal : IsMin x
  · right
    by_contra outer
    obtain ⟨y, strict⟩ := not_isMin_iff.mp outer
    have onCore := path.cover_of_core_minimal_mark_with_lower x minimal strict after
    have onSource := path.cover_of_terminal_cover onCore
    exact before.2 b (by omega) onSource
  · exact Or.inl minimal

#print axioms BeatDeletionPath.core_mark_is_middle_or_ambient_minimal_of_drop

#print axioms categoricalCover_of_retraction_with_replacement
#print axioms BeatDeletionPath.cover_of_core_maximal_mark_with_upper
#print axioms BeatDeletionPath.cover_of_core_minimal_mark_with_lower
#print axioms BeatDeletionPath.ordinary_le_succ_of_core_maximal_mark

end FiniteTopology
