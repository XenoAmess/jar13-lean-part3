module

public import FiniteTopologyLSWeakDeletionHighTargetGapTwoDisconnected
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetRetractAddFive

@[expose] public section

namespace FiniteTopology.HighTarget

/-- A weak deletion from a connected finite source has no order retract
isomorphic to a checked disconnected encoded order. -/
theorem not_retract_of_checked_disconnection
    {P Q : Type*} [PartialOrder P] [Finite P] [PartialOrder Q]
    {x : P} (weak : IsWeakPoint x) (connected : orderComponentCount P = 1)
    (d : WeakDeletionOrderRetract x Q) {n : Nat} {r : Rows} {label : Nat}
    (order : StrictOrder n r) (base : Q ≃o CategoryOrder order)
    (checked : disconnectionCheck n r label = true) : False := by
  obtain ⟨q, paths⟩ := d.exists_reach weak connected
  have one : orderComponentCount Q = 1 :=
    orderComponentCount_eq_one_of_connected q paths
  exact not_orderComponentCount_one_of_checked_disconnection order checked
    ((orderComponentCount_congr base).symm.trans one)

#print axioms not_retract_of_checked_disconnection

end FiniteTopology.HighTarget
