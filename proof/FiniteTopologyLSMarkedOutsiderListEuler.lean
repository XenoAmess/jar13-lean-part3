module

public import FiniteTopologyLSMarkedSingleOutsiderOrdinaryChecks
public import FiniteTopologyIncidenceEuler

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

/-- The enumerated order faces are already distinct, so the Euler calculation can sum
their list directly. -/
def listOrderEuler (n : Nat) (rows : Rows) : Int :=
  1 - ((orderComplex n rows).map fun face => (-1 : Int) ^ sizeMask n face).sum

theorem listOrderEuler_eq (n : Nat) (rows : Rows) :
    listOrderEuler n rows = orderEuler n rows := by
  rw [orderEuler_eq_one_sub_signedFaceSum]
  unfold listOrderEuler signedFaceSum
  rw [List.sum_toFinset _ (orderComplex_nodup n rows)]

theorem obstructionCheck_none_of_listOrderEuler {n : Nat} {rows : Rows}
    (different : (listOrderEuler n rows != 1) = true) :
    obstructionCheck n rows none = true := by
  rw [listOrderEuler_eq] at different
  exact different

#print axioms listOrderEuler_eq
#print axioms obstructionCheck_none_of_listOrderEuler

end FiniteTopology.MarkedOrder.ThirteenOneSide