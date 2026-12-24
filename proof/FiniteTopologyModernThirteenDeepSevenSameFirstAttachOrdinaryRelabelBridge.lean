module

public import FiniteTopologyModernThirteenDeepSevenSameFirstAttachOrdinaryRelabelArithmetic
public import FiniteTopologyModernThirteenDeepSevenSameFastOrdinaryIntermediateAudit

@[expose] public section

namespace FiniteTopology.OrdinaryRelabelArithmetic

open DeepEightCatalogue MarkedOrder ThirteenDeepSevenSame

def Ticket.toRoute {n : Nat} (t : Ticket n) : OrdinaryRoute n := ⟨t.source,⟨t.label⟩,0⟩

theorem mask_eq (p : Nat → Bool) (n : Nat) : mask p n = extensionMask p n := by
  induction n with
  | zero => rfl
  | succ n progress => simp only [mask,extensionMask,progress]

theorem Ticket.check_eq {n : Nat} (t : Ticket n) :
    t.check = t.toRoute.checkWithInverse t.target t.inverse := by
  have edge (a b : Nat) : strict t.target a b = FiniteTopology.strict t.target a b := rfl
  simp only [check,OrdinaryRoute.checkWithInverse,Ticket.toRoute,mask_eq,edge]

theorem Ticket.markedIso {n : Nat} [NeZero n] (t : Ticket n) (checked : t.check = true)
    (source : StrictOrder n t.source) (pin : Fin n) :
    ∃ next : StrictOrder n t.target,
      ∃ iso : CategoryOrder source ≃o CategoryOrder next, iso pin = t.label.get pin := by
  have accepted : t.toRoute.checkWithInverse t.target t.inverse = true := t.check_eq ▸ checked
  have edges := OrdinaryRoute.correct_of_inverse_checked accepted
  have marked : (MarkedRelabel.mk t.label).correct t.source t.target pin (t.label.get pin) :=
    ⟨edges.1,rfl,edges.2.2⟩
  exact MarkedRelabel.correct_sound marked source

#print axioms Ticket.check_eq
#print axioms Ticket.markedIso

end FiniteTopology.OrdinaryRelabelArithmetic