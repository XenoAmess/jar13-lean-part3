module

public import FiniteTopologyLSWeakDeletionBipartiteThreeRetract
public import FiniteTopologyLSWeakDeletionSubdivisionMonotonicity
public import FiniteTopologyModernThirteenDeepSevenSourceGeometryAllSurvivors
import all FiniteTopologyR139BipartiteThreeOrderBasics

@[expose] public section

namespace FiniteTopology.R139TwoBeat

open Topology MarkedOrder
open MarkedOrder.ThirteenDeepSevenSourceGeometry

set_option linter.style.haveILetI false

def index (m : Nat) : BipartiteThreeOrder m ≃ Fin (3+m) :=
  finSumFinEquiv

def rowLe (rows : Rows) (x y : Fin 11) : Prop :=
  x = y ∨ strict rows x y = true

instance (rows : Rows) (x y : Fin 11) : Decidable (rowLe rows x y) := by
  unfold rowLe
  infer_instance

theorem shared_three_base_discrete (x y : CategoryOrder bipartiteThreeBase) :
    x ≤ y ↔ x = y := by
  change (x = y ∨ strict [0, 0, 0] x.val y.val = true) ↔ x = y
  have none : ∀ a b : Fin 3, strict [0, 0, 0] a.val b.val = false := by decide +kernel
  rw [none (x : Fin 3) (y : Fin 3)]
  simp

instance (m : Nat) (x y : BipartiteThreeOrder m) : Decidable (x ≤ y) := by
  change Sum (CategoryOrder bipartiteThreeBase) (Fin m) at x y
  cases x <;> cases y
  · rename_i a b
    letI : Decidable (a = b) :=
      inferInstanceAs (Decidable ((show Fin 3 from a) = (show Fin 3 from b)))
    exact decidable_of_iff (a = b)
      ((DiscreteMaxima.base_le_base _ _).trans (shared_three_base_discrete _ _)).symm
  · exact isTrue (DiscreteMaxima.base_le_apex _ _)
  · exact isFalse (DiscreteMaxima.not_apex_le_base _ _)
  · exact decidable_of_iff (_ = _) (DiscreteMaxima.apex_le_apex _ _).symm

structure SharedCoreWitness (m : Nat) where
  inclusion : Fin (3+m) → Fin 11
  projection : Fin 11 → Fin (3+m)

def strictLowerLabels (rows : Rows) (top : Fin 11) : Finset (Fin 11) :=
  Finset.univ.filter (fun vertex => strict rows vertex top = true)

/-- The supplied maps preserve the two finite orders, split their composition,
and put at most four old vertices below each selected maximum. -/
def SharedCoreWitness.Valid {m : Nat} (rows : Rows) (w : SharedCoreWitness m) : Prop :=
  (∀ x y : BipartiteThreeOrder m, x ≤ y →
    rowLe rows (w.inclusion (index m x)) (w.inclusion (index m y))) ∧
  (∀ x y : Fin 11, rowLe rows x y →
    (index m).symm (w.projection x) ≤ (index m).symm (w.projection y)) ∧
  (∀ x : Fin (3+m), w.projection (w.inclusion x) = x) ∧
  (∀ k : Fin m, (strictLowerLabels rows (w.inclusion (index m (DiscreteMaxima.apex k)))).card ≤ 4)

instance {m : Nat} (rows : Rows) (w : SharedCoreWitness m) : Decidable (w.Valid rows) := by
  unfold SharedCoreWitness.Valid
  infer_instance

private theorem strictLower_bound_with_two_outside
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (core : Finset P) (x : P) (budget : Nat.card P ≤ core.card + 2)
    (old : Nat.card {y : core // (y : P) < x} ≤ 4) :
    Nat.card {y : P // y < x} ≤ 6 := by
  classical
  let encode : {y : P // y < x} → ({y : core // (y : P) < x} ⊕ {y : P // y ∉ core}) :=
    fun y => if member : (y : P) ∈ core then Sum.inl ⟨⟨y.val, member⟩, y.property⟩
      else Sum.inr ⟨y.val, member⟩
  let ambient : ({y : core // (y : P) < x} ⊕ {y : P // y ∉ core}) → P :=
    Sum.elim (fun y => y.val.val) Subtype.val
  have returned (y : {y : P // y < x}) : ambient (encode y) = y.val := by
    change ambient (if member : (y : P) ∈ core then Sum.inl ⟨⟨y.val, member⟩, y.property⟩
      else Sum.inr ⟨y.val, member⟩) = y.val
    split <;> rfl
  have injection : Function.Injective encode := by
    intro y z same
    exact Subtype.ext ((returned y).symm.trans ((congrArg ambient same).trans (returned z)))
  have sum := Nat.card_le_card_of_injective encode injection
  rw [Nat.card_sum] at sum
  let outsideEquiv : {y : P // y ∉ core} ≃ ↥(Finset.univ \ core) :=
    ⟨fun y => ⟨y.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, y.property⟩⟩,
      fun y => ⟨y.val, (Finset.mem_sdiff.mp y.property).2⟩, fun _ => rfl, fun _ => rfl⟩
  have count : Nat.card {y : P // y ∉ core} + core.card = Nat.card P := by
    calc
      Nat.card {y : P // y ∉ core} + core.card = (Finset.univ \ core : Finset P).card + core.card := by
        rw [Nat.card_congr outsideEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = (Finset.univ : Finset P).card := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ core)
      _ = Nat.card P := by simp [Nat.card_eq_fintype_card]
  omega

/-- An eleven-point core with the checked shared maxima gives the corresponding
ordinary lower bound after any weak deletion from the original source. -/
theorem SharedCoreWitness.survivor_floor {m b : Nat} (enough : 2 ≤ m)
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {core : Finset P}
    (path : BeatDeletionPath Finset.univ core) (size : Nat.card P ≤ core.card + 2)
    {rows : Rows} (ord : StrictOrder 11 rows) (labels : CategoryOrder ord ≃o core)
    (w : SharedCoreWitness m) (certificate : w.Valid rows)
    (x : P) (weak : IsWeakPoint x)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) :
    m ≤ b := by
  obtain ⟨inclusionOrder, projectionOrder, fixed, lowerCard⟩ := certificate
  obtain ⟨⟨retract, fixes⟩, _⟩ := path.orderRetraction_and_lowerHomotopy
  let full : P →o (Finset.univ : Finset P) :=
    ⟨fun p => ⟨p, Finset.mem_univ p⟩, fun _ _ le => le⟩
  let embed : BipartiteThreeOrder m →o P :=
    ⟨fun p => (labels (w.inclusion (index m p))).val,
      fun a b h => labels.monotone (inclusionOrder a b h)⟩
  let project : P →o BipartiteThreeOrder m :=
    ⟨fun p => (index m).symm (w.projection (labels.symm (retract (full p)))),
      fun a b h => projectionOrder _ _ (labels.symm.monotone (retract.monotone (full.monotone h)))⟩
  have leftInverse : Function.LeftInverse project embed := by
    intro p
    let existing := labels (w.inclusion (index m p))
    have useExisting : retract (full (embed p)) = existing :=
      Subtype.ext (fixes (full (embed p)) existing.property)
    calc
      project (embed p) =
          (index m).symm (w.projection (show Fin 11 from labels.symm existing)) :=
        congrArg (fun z : core => (index m).symm (w.projection (show Fin 11 from labels.symm z))) useExisting
      _ = (index m).symm (w.projection (w.inclusion ((index m) p))) :=
        congrArg (fun z : CategoryOrder ord => (index m).symm (w.projection (show Fin 11 from z)))
          (labels.symm_apply_apply (w.inclusion ((index m) p)))
      _ = (index m).symm ((index m) p) := congrArg (index m).symm (fixed _)
      _ = p := (index m).symm_apply_apply p
  have smallLink (k : Fin m) : Nat.card {y : P // y < embed (DiscreteMaxima.apex k)} ≤ 6 := by
    let top := w.inclusion (index m (DiscreteMaxima.apex k))
    let old := strictLowerLabels rows top
    let send : {y : core // (y : P) < embed (DiscreteMaxima.apex k)} → old := fun y =>
      ⟨labels.symm y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have prior : y.val < labels (show CategoryOrder ord from top) := y.property
        have strict := (labels.lt_iff_lt).mp (show labels (labels.symm y.val) < labels
          (show CategoryOrder ord from top) by simpa only [OrderIso.apply_symm_apply] using prior)
        have relation : labels.symm y.val = (show CategoryOrder ord from top) ∨
          FiniteTopology.strict rows (show Fin 11 from labels.symm y.val).val top.val = true := strict.le
        exact relation.resolve_left strict.ne⟩⟩
    have unique : Function.Injective send := by
      intro a b equal
      exact Subtype.ext (labels.symm.injective (congrArg Subtype.val equal))
    have count := Nat.card_le_card_of_injective send unique
    have card : Nat.card old = old.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe old)
    exact strictLower_bound_with_two_outside core _ size (count.trans (card.le.trans (lowerCard k)))
  exact target_ordinary_ge_of_weakDeletion_of_bipartiteThree_retract enough embed project
    leftInverse x weak (fun k located _ => located ▸ smallLink k) after

#print axioms SharedCoreWitness.survivor_floor

end FiniteTopology.R139TwoBeat
