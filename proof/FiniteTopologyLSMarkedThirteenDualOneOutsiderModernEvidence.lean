module

public import FiniteTopologyLSMarkedThirteenDualOneOutsiderModernGeometry
public import FiniteTopologyLSMarkedThirteenDualPathModernExplicitEndpoint

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDualOneOutsider

open Topology ThirteenDualPath

abbrev OneLinkEvidence := CandidateEvidence ⊕ ExplicitCandidateEvidence

def OneLinkEvidence.rows : OneLinkEvidence → Rows
  | .inl e => e.rows
  | .inr e => e.rows

def OneLinkEvidence.pin : OneLinkEvidence → Fin 13
  | .inl e => e.pin
  | .inr e => e.pin

def OneLinkEvidence.check : OneLinkEvidence → Bool
  | .inl e => e.check
  | .inr e => e.check

theorem OneLinkEvidence.diagonal {P : Type*} [PartialOrder P] {x : P}
    {a i b j : Nat} {e : OneLinkEvidence} (verified : OneLinkEvidence.check e = true)
    (order : StrictOrder 13 (OneLinkEvidence.rows e))
    (iso : CategoryOrder order ≃o P) (mark : iso (OneLinkEvidence.pin e) = x)
    (before : EndpointAt P a i) (after : EndpointAt {y : P // y ≠ x} b j) :
    (a,i) = (b,j) := by
  cases e with
  | inl small => exact small.diagonal verified order iso mark before after
  | inr large => exact large.diagonal verified order iso mark before after

structure VerifiedOneLinkEvidence where
  evidence : OneLinkEvidence
  verified : OneLinkEvidence.check evidence = true

#print axioms OneLinkEvidence.diagonal

end FiniteTopology.MarkedOrder.ThirteenDualOneOutsider
