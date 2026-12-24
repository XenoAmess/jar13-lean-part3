module

public import FiniteTopologyR139TwoBeatAvoidingCoreFloor
import all FiniteTopologyLSWeakDeletionUntouchedBeatCore

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.AvoidingFive

open Topology R139TwoBeat

abbrev TwoFiveOrder := DiscreteMaxima (CategoryOrder twoBase) 5
def twoFiveIndex : TwoFiveOrder ≃ Fin 7 := finSumFinEquiv

instance : Fintype TwoFiveOrder := inferInstanceAs (Fintype (Fin 2 ⊕ Fin 5))

instance (x y : TwoFiveOrder) : Decidable (x ≤ y) := by
  change Sum (CategoryOrder twoBase) (Fin 5) at x y
  cases x <;> cases y
  · rename_i a b
    letI : Decidable (a = b) :=
      inferInstanceAs (Decidable ((show Fin 2 from a) = (show Fin 2 from b)))
    exact decidable_of_iff (a = b) ((DiscreteMaxima.base_le_base _ _).trans (twoBase_discrete _ _)).symm
  · exact isTrue (DiscreteMaxima.base_le_apex _ _)
  · exact isFalse (DiscreteMaxima.not_apex_le_base _ _)
  · exact decidable_of_iff (_ = _) (DiscreteMaxima.apex_le_apex _ _).symm

structure Witness where
  inclusion : Fin 7 → Fin 11
  projection : Fin 11 → Fin 7

def Witness.Retracts (w : Witness) (rows : Rows) : Prop :=
  (∀ x y : TwoFiveOrder, x ≤ y →
      localLe rows (w.inclusion (twoFiveIndex x)) (w.inclusion (twoFiveIndex y))) ∧
  (∀ x y : Fin 11, localLe rows x y →
      twoFiveIndex.symm (w.projection x) ≤ twoFiveIndex.symm (w.projection y)) ∧
  (∀ x : Fin 7, w.projection (w.inclusion x) = x)

instance (w : Witness) (rows : Rows) : Decidable (w.Retracts rows) := by
  unfold Witness.Retracts
  infer_instance

def Witness.Avoids (w : Witness) (marks : List Nat) : Prop :=
  ∀ x : Fin 7, (w.inclusion x).val ∉ marks

instance (w : Witness) (marks : List Nat) : Decidable (w.Avoids marks) := by
  unfold Witness.Avoids
  infer_instance

def Witness.Valid (w : Witness) (rows : Rows) (mark : Fin 11) : Prop :=
  w.Retracts rows ∧ ∀ x : Fin 7, w.inclusion x ≠ mark

theorem Witness.valid_of_mem {w : Witness} {rows : Rows} {marks : List Nat}
    (retracts : w.Retracts rows) (avoids : w.Avoids marks) {mark : Fin 11}
    (member : mark.val ∈ marks) : w.Valid rows mark :=
  ⟨retracts, fun x eq => avoids x (eq.symm ▸ member)⟩

/-- Removing a label outside a split K(2,5) retract preserves a five-open lower bound. -/
theorem Witness.survivor_floor
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {core : Finset P}
    (path : BeatDeletionPath Finset.univ core) {rows : Rows} (ord : StrictOrder 11 rows)
    (labels : CategoryOrder ord ≃o core) (w : Witness) (mark : Fin 11)
    (certificate : w.Valid rows mark) {b : Nat}
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ (labels mark).val}) b) :
    5 ≤ b := by
  obtain ⟨⟨inclusionOrder, projectionOrder, fixed⟩, away⟩ := certificate
  obtain ⟨⟨retract, fixes⟩, _⟩ := path.orderRetraction_and_lowerHomotopy
  let full : P →o (Finset.univ : Finset P) :=
    ⟨fun p => ⟨p, Finset.mem_univ p⟩, fun _ _ le => le⟩
  let survivor := {v : P // v ≠ (labels mark).val}
  let embed : TwoFiveOrder →o survivor :=
    ⟨fun p => ⟨(labels (w.inclusion (twoFiveIndex p))).val,
      fun equal => away (twoFiveIndex p) (labels.injective (Subtype.ext equal))⟩,
      fun a b h => labels.monotone (inclusionOrder a b h)⟩
  let project : survivor →o TwoFiveOrder :=
    ⟨fun p => twoFiveIndex.symm (w.projection (labels.symm (retract (full p.val)))),
      fun a b h => projectionOrder _ _ (labels.symm.monotone (retract.monotone (full.monotone h)))⟩
  have leftInverse : Function.LeftInverse project embed := by
    intro p
    let existing := labels (w.inclusion (twoFiveIndex p))
    have useExisting : retract (full (embed p).val) = existing :=
      Subtype.ext (fixes (full (embed p).val) existing.property)
    calc
      project (embed p) =
          twoFiveIndex.symm (w.projection (show Fin 11 from labels.symm existing)) :=
        congrArg (fun z : core => twoFiveIndex.symm (w.projection (show Fin 11 from labels.symm z))) useExisting
      _ = twoFiveIndex.symm (w.projection (w.inclusion (twoFiveIndex p))) :=
        congrArg (fun z : CategoryOrder ord => twoFiveIndex.symm (w.projection (show Fin 11 from z)))
          (labels.symm_apply_apply (w.inclusion (twoFiveIndex p)))
      _ = twoFiveIndex.symm (twoFiveIndex p) := congrArg twoFiveIndex.symm (fixed _)
      _ = p := twoFiveIndex.symm_apply_apply p
  have clean : NoBeat (CategoryOrder twoBase) := noBeatCheck_sound twoBase (by decide +kernel)
  let _ : Nontrivial (CategoryOrder twoBase) := Fin.nontrivial_iff_two_le.mpr (by decide)
  have ordinary : HasOrdinaryCategory (WithLowerSet TwoFiveOrder) 5 :=
    DiscreteMaxima.hasOrdinaryCategory clean (by decide)
  have cover := cover_of_order_retract embed project leftInverse after
  exact Nat.le_of_not_gt (fun tooSmall => ordinary.2 b tooSmall cover)

def CoversMarks (parents : List Rows) (selected : List (Nat × List Nat)) : Prop :=
  ∀ {address : Nat} {row : Rows}, parents[address]? = some row →
    ∀ {marks : List Nat}, (address, marks) ∈ selected → ∀ mark : Fin 11,
      mark.val ∈ marks → ∃ w : Witness, w.Valid row mark

structure MarkCertificate where
  witness : Witness
  marks : List Nat

def MarkCertificate.Checked (entry : MarkCertificate) (row : Rows) : Prop :=
  entry.witness.Retracts row ∧ entry.witness.Avoids entry.marks

instance (entry : MarkCertificate) (row : Rows) : Decidable (entry.Checked row) := by
  unfold MarkCertificate.Checked
  infer_instance

theorem CoversMarks.nil {parents : List Rows} : CoversMarks parents [] := by
  intro address row located marks member
  cases member

theorem CoversMarks.cons {parents : List Rows} {selected : List (Nat × List Nat)}
    {address : Nat} {row : Rows} (located : parents[address]? = some row)
    {entries : List MarkCertificate} (checked : ∀ entry ∈ entries, entry.Checked row)
    (tail : CoversMarks parents selected) :
    CoversMarks parents ((address, entries.flatMap MarkCertificate.marks) :: selected) := by
  intro address' row' located' marks member mark chosen
  rcases List.mem_cons.mp member with current | later
  · have equalAddress := congrArg Prod.fst current
    cases equalAddress
    have equalRow := Option.some.inj (located'.symm.trans located)
    cases equalRow
    have atMarks : marks = entries.flatMap MarkCertificate.marks := congrArg Prod.snd current
    rw [atMarks] at chosen
    obtain ⟨entry, belongs, avoids⟩ := List.mem_flatMap.mp chosen
    exact ⟨entry.witness, Witness.valid_of_mem (checked entry belongs).1 (checked entry belongs).2 avoids⟩
  · exact tail located' later mark chosen

theorem CoversMarks.append {parents : List Rows} {xs ys : List (Nat × List Nat)}
    (left : CoversMarks parents xs) (right : CoversMarks parents ys) :
    CoversMarks parents (xs ++ ys) := by
  intro address row located marks member mark chosen
  rcases List.mem_append.mp member with inLeft | inRight
  · exact left located inLeft mark chosen
  · exact right located inRight mark chosen

#print axioms Witness.survivor_floor
#print axioms Witness.valid_of_mem
#print axioms CoversMarks.cons

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.AvoidingFive
