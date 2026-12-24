module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim534Catalogue
public import FiniteTopologyLSWeakDeletionHighTargetGapTwoDisconnectionMask
public import FiniteTopologyLSWeakDeletionHighTargetGapTwoDisconnectedRetract
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetRetractAddFive

public import FiniteTopologyLSWeakDeletionHighTargetGapTwoCutPart00
public import FiniteTopologyLSWeakDeletionHighTargetGapTwoCutPart01
public import FiniteTopologyLSWeakDeletionHighTargetGapTwoCutPart02
public import FiniteTopologyLSWeakDeletionHighTargetGapTwoCutPart03

@[expose] public section

/-! The disconnected encoded survivor rows remaining one point above the
sharp source budget for target ordinary category four. -/

namespace FiniteTopology.HighTarget

def extraGapTwoDisconnectedRows : List (Rows × Nat) :=
  extraGapTwoCutPart00 ++ lowDim534Cuts ++ extraGapTwoCutPart01 ++
    extraGapTwoCutPart02 ++ extraGapTwoCutPart03

private theorem extraGapTwoCuts_append {left right : List (Rows × Nat)}
    (hl : left.all (fun (r, cut) => disconnectionCheck 12 r cut) = true)
    (hr : right.all (fun (r, cut) => disconnectionCheck 12 r cut) = true) :
    (left ++ right).all (fun (r, cut) => disconnectionCheck 12 r cut) = true :=
  List.all_append.trans (Bool.and_eq_true_iff.mpr ⟨hl,hr⟩)

theorem extraGapTwoDisconnectedRows_checked :
    extraGapTwoDisconnectedRows.all (fun (r, cut) => disconnectionCheck 12 r cut) = true :=
  extraGapTwoCuts_append extraGapTwoCutPart00_checked
    (extraGapTwoCuts_append lowDim534Cuts_checked
      (extraGapTwoCuts_append extraGapTwoCutPart01_checked
        (extraGapTwoCuts_append extraGapTwoCutPart02_checked extraGapTwoCutPart03_checked)))

#print axioms extraGapTwoDisconnectedRows_checked

theorem not_retract_of_gap_two_extra_residual
    {P Q : Type*} [PartialOrder P] [Finite P] [PartialOrder Q]
    {x : P} (weak : IsWeakPoint x) (connected : orderComponentCount P = 1)
    (d : WeakDeletionOrderRetract x Q) {r : Rows} {label : Nat}
    (order : StrictOrder 12 r) (base : Q ≃o CategoryOrder order)
    (member : (r, label) ∈ extraGapTwoDisconnectedRows) : False := by
  have checked := List.all_eq_true.mp extraGapTwoDisconnectedRows_checked (r,label) member
  change disconnectionCheck 12 r label = true at checked
  exact not_retract_of_checked_disconnection (P := P) (Q := Q) (n := 12)
    (r := r) (label := label) weak connected d order base checked

#print axioms not_retract_of_checked_disconnection
#print axioms not_retract_of_gap_two_extra_residual

end FiniteTopology.HighTarget