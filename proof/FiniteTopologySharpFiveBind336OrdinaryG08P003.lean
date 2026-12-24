module

public import FiniteTopologySharpFiveBind336OrdinaryCore
public import FiniteTopologySharpRise336TypedRecords0101

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group08

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def keys012 : List Rows := [
  [4088, 4088, 4080, 3968, 4032, 4032, 0, 0, 0, 0, 0, 0], [4088, 4088, 4080, 4032, 4032, 4032, 0, 0, 0, 0, 0, 0]
]

def pending012 : List Rows := []

def decisions012 : List AttachedDecision := [
  .excluded FiniteTopology.HighTarget.Shape336.Batch0101.entry007 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0101.entry007_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0101.entry007_checked).2).2),
  .excluded FiniteTopology.HighTarget.Shape336.Batch0101.entry008 (beq_iff_eq.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0101.entry008_checked).1) (through_three_of_checked (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp FiniteTopology.HighTarget.Shape336.Batch0101.entry008_checked).2).2)
]

theorem checked012 : CoveredList keys012 pending012 :=
  fun listed => Or.inl (mem_decisions_of_equal_keys (evidence := decisions012) rfl listed)

def packageKeys003 : List Rows := keys012

def packagePending003 : List Rows := pending012

theorem packageCovered003 : CoveredList packageKeys003 packagePending003 :=
  checked012

#print axioms packageCovered003

end FiniteTopology.SharpFiveResidual.Bind336Ordinary.Group08
