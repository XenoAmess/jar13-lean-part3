module

public import FiniteTopologyLSWeakDeletionUntouchedBeatCore
public import FiniteTopologyR139BipartiteThreeOrderBasics
import all FiniteTopologyLSWeakDeletionUntouchedBeatCore

@[expose] public section

namespace FiniteTopology.R139TwoBeat

open Topology

set_option linter.style.haveILetI false
set_option maxHeartbeats 0

def twoBase : StrictOrder 2 [0, 0] := orderCheck_sound (by decide +kernel)
abbrev TwoFourOrder := DiscreteMaxima (CategoryOrder twoBase) 4
def twoFourIndex : TwoFourOrder ≃ Fin 6 := finSumFinEquiv

instance instAvoidingTwoFourFintype : Fintype TwoFourOrder := inferInstanceAs (Fintype (Fin 2 ⊕ Fin 4))

theorem twoBase_discrete (x y : CategoryOrder twoBase) : x ≤ y ↔ x = y := by
  change (x = y ∨ strict [0, 0] x.val y.val = true) ↔ x = y
  have none : ∀ a b : Fin 2, strict [0, 0] a.val b.val = false := by decide +kernel
  rw [none (x : Fin 2) (y : Fin 2)]
  simp

instance instAvoidingTwoFourDecidableLE (x y : TwoFourOrder) : Decidable (x ≤ y) := by
  change Sum (CategoryOrder twoBase) (Fin 4) at x y
  cases x <;> cases y
  · rename_i a b
    letI : Decidable (a = b) :=
      inferInstanceAs (Decidable ((show Fin 2 from a) = (show Fin 2 from b)))
    exact decidable_of_iff (a = b) ((DiscreteMaxima.base_le_base _ _).trans (twoBase_discrete _ _)).symm
  · exact isTrue (DiscreteMaxima.base_le_apex _ _)
  · exact isFalse (DiscreteMaxima.not_apex_le_base _ _)
  · exact decidable_of_iff (_ = _) (DiscreteMaxima.apex_le_apex _ _).symm

def localLe (rows : Rows) (x y : Fin 11) : Prop :=
  x = y ∨ strict rows x y = true

instance instAvoidingLocalDecidableLE (rows : Rows) (x y : Fin 11) : Decidable (localLe rows x y) := by
  unfold localLe
  infer_instance

structure AvoidingCoreWitness where
  inclusion : Fin 6 → Fin 11
  projection : Fin 11 → Fin 6

/-- An induced split retract whose selected vertices avoid the deleted label. -/
def AvoidingCoreWitness.Valid (w : AvoidingCoreWitness) (rows : Rows) (mark : Fin 11) : Prop :=
  (∀ x y : TwoFourOrder, x ≤ y →
      localLe rows (w.inclusion (twoFourIndex x)) (w.inclusion (twoFourIndex y))) ∧
  (∀ x y : Fin 11, localLe rows x y →
      twoFourIndex.symm (w.projection x) ≤ twoFourIndex.symm (w.projection y)) ∧
  (∀ x : Fin 6, w.projection (w.inclusion x) = x) ∧
  (∀ x : Fin 6, w.inclusion x ≠ mark)

instance instDecidableAvoidingCoreValid (w : AvoidingCoreWitness) (rows : Rows) (mark : Fin 11) : Decidable (w.Valid rows mark) := by
  unfold AvoidingCoreWitness.Valid
  infer_instance

theorem AvoidingCoreWitness.survivor_floor
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {core : Finset P}
    (path : BeatDeletionPath Finset.univ core) {rows : Rows} (ord : StrictOrder 11 rows)
    (labels : CategoryOrder ord ≃o core) (w : AvoidingCoreWitness) (mark : Fin 11)
    (certificate : w.Valid rows mark) {b : Nat}
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ (labels mark).val}) b) :
    4 ≤ b := by
  obtain ⟨inclusionOrder, projectionOrder, fixed, away⟩ := certificate
  obtain ⟨⟨retract, fixes⟩, _⟩ := path.orderRetraction_and_lowerHomotopy
  let full : P →o (Finset.univ : Finset P) :=
    ⟨fun p => ⟨p, Finset.mem_univ p⟩, fun _ _ le => le⟩
  let survivor := {v : P // v ≠ (labels mark).val}
  let embed : TwoFourOrder →o survivor :=
    ⟨fun p => ⟨(labels (w.inclusion (twoFourIndex p))).val,
      fun equal => away (twoFourIndex p) (labels.injective (Subtype.ext equal))⟩,
      fun a b h => labels.monotone (inclusionOrder a b h)⟩
  let project : survivor →o TwoFourOrder :=
    ⟨fun p => twoFourIndex.symm (w.projection (labels.symm (retract (full p.val)))),
      fun a b h => projectionOrder _ _ (labels.symm.monotone (retract.monotone (full.monotone h)))⟩
  have leftInverse : Function.LeftInverse project embed := by
    intro p
    let existing := labels (w.inclusion (twoFourIndex p))
    have useExisting : retract (full (embed p).val) = existing :=
      Subtype.ext (fixes (full (embed p).val) existing.property)
    calc
      project (embed p) =
          twoFourIndex.symm (w.projection (show Fin 11 from labels.symm existing)) :=
        congrArg (fun z : core => twoFourIndex.symm (w.projection (show Fin 11 from labels.symm z))) useExisting
      _ = twoFourIndex.symm (w.projection (w.inclusion (twoFourIndex p))) :=
        congrArg (fun z : CategoryOrder ord => twoFourIndex.symm (w.projection (show Fin 11 from z)))
          (labels.symm_apply_apply (w.inclusion (twoFourIndex p)))
      _ = twoFourIndex.symm (twoFourIndex p) := congrArg twoFourIndex.symm (fixed _)
      _ = p := twoFourIndex.symm_apply_apply p
  have clean : NoBeat (CategoryOrder twoBase) := noBeatCheck_sound twoBase (by decide +kernel)
  letI : Nontrivial (CategoryOrder twoBase) := Fin.nontrivial_iff_two_le.mpr (by decide)
  have ordinary : HasOrdinaryCategory (WithLowerSet TwoFourOrder) 4 :=
    DiscreteMaxima.hasOrdinaryCategory clean (by decide)
  have cover := cover_of_order_retract embed project leftInverse after
  exact Nat.le_of_not_gt (fun tooSmall => ordinary.2 b tooSmall cover)

#print axioms AvoidingCoreWitness.survivor_floor

end FiniteTopology.R139TwoBeat
