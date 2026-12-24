module

public import FiniteTopologyDeepEightStrictDropSurvivorGate
public import FiniteTopologyDeepEightUpperCoreShapeAudit

@[expose] public section

namespace FiniteTopology.DeepEightStrictDrop

open MarkedOrder DeepEightCatalogue DeepEightScreen WeakDeletionMaskedBeat

/-- The finite quotient retains an explicit permutation for every accepted row. -/
structure StrictRelabel where
  classIndex : Nat
  labels : MarkedRelabel 13

def StrictRelabel.check (pick : StrictRelabel) (source : Rows) (mark : Fin 13)
    (representatives : Array Rows) : Bool :=
  (CoreRelabelPick.mk pick.classIndex pick.labels).check representatives source mark 12

def StrictRelabel.Covers (representatives : Array Rows) (source : Rows) (mark : Fin 13) : Prop :=
  ∀ order : StrictOrder 13 source, strictDropCandidate source mark = true →
    ∃ (i : Nat) (target : Rows), representatives[i]? = some target ∧
      ∃ targetOrder : StrictOrder 13 target, ∃ labels : CategoryOrder order ≃o CategoryOrder targetOrder,
        labels mark = (12 : Fin 13)

theorem StrictRelabel.sound {representatives : Array Rows} {r : Rows} {mark : Fin 13} {pick : StrictRelabel}
    (checked : pick.check r mark representatives = true) :
    StrictRelabel.Covers representatives r mark := by
  intro order _
  obtain ⟨target, found, targetOrder, labels, pinned⟩ := CoreRelabelPick.sound checked order
  exact ⟨pick.classIndex, target, found, targetOrder, labels, pinned⟩

/-- Weak-point contraction is a cheap necessary part of the complete screen. -/
theorem strictDropCandidate_weak {r : Rows} {mark : Fin 13}
    (passed : strictDropCandidate r mark = true) :
    maskedWeak (upperMasks 13 r) (lowerMasks 13 r) mark = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passed).1).2


def checkCandidateRoute (representatives : Array Rows) (source : Rows) (mark : Fin 13)
    (pick : Option StrictRelabel) : Bool :=
  match pick with
  | none => !(maskedWeak (upperMasks 13 source) (lowerMasks 13 source) mark) || !strictDropCandidate source mark
  | some route => route.check source mark representatives

theorem checkedCandidateRoute_sound {representatives : Array Rows} {r : Rows} {mark : Fin 13}
    {pick : Option StrictRelabel} (checked : checkCandidateRoute representatives r mark pick = true) :
    StrictRelabel.Covers representatives r mark := by
  cases pick with
  | none =>
    intro _ passed
    simp [checkCandidateRoute, strictDropCandidate_weak passed, passed] at checked
  | some chosen => exact StrictRelabel.sound checked

structure LastInsertionWitnesses where
  rows : Rows
  routes : List (DownUpDescriptor × StrictRelabel)

def LastInsertionWitnesses.check (w : LastInsertionWitnesses) (representatives : Array Rows) : Bool :=
  (beatInsertionDescriptorsAt 12 w.rows 11).all fun d =>
    let picked := (w.routes.find? (fun entry => d.below == entry.1.below && d.above == entry.1.above)).map Prod.snd
    checkCandidateRoute representatives (appendDownUp 12 w.rows d) 11 picked

theorem LastInsertionWitnesses.sound {representatives : Array Rows} {w : LastInsertionWitnesses}
    (checked : w.check representatives = true) {d : DownUpDescriptor}
    (present : d ∈ beatInsertionDescriptorsAt 12 w.rows 11) :
    StrictRelabel.Covers representatives (appendDownUp 12 w.rows d) 11 :=
  checkedCandidateRoute_sound (List.all_eq_true.mp checked d present)

#print axioms StrictRelabel.sound
#print axioms checkedCandidateRoute_sound
#print axioms LastInsertionWitnesses.sound

end FiniteTopology.DeepEightStrictDrop

