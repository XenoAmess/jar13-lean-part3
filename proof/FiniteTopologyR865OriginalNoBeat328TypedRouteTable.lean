module

public import FiniteTopologyR865OriginalNoBeat328DonorBankTransfer

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks WeakDeletionLevelLayouts
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328CheckRouteTicket (donorBase : List Nat) (bank : List (List Nat))
    (route : List Nat × Original328Transfer) : Bool :=
  route.2.check route.1 && (route.2.donorBase == donorBase) && bank.contains route.2.donorTops

theorem original328_donor_of_route_ticket {donorBase : List Nat} {bank : List (List Nat)}
    {route : List Nat × Original328Transfer}
    (good : original328CheckRouteTicket donorBase bank route = true)
    (bankChecked : bank.all (original328CheckDonor donorBase) = true)
    (source : StrictOrder 13 (rowsFromLower 13 (route.1 ++ route.2.sourceTops))) :
    ∃ rows : Rows, ∃ donor : StrictOrder 13 rows,
      rows.length = 13 ∧
      R490FloorChecks.noBeatCheck 12 3 8 7 originalNoBeat13SmallSourceKeys
        originalNoBeat13SmallTargetRows rows = true ∧
      minimaDegreeSorted 13 3 rows = true ∧
      Nonempty (CategoryOrder donor ≃o CategoryOrder source) := by
  simp only [original328CheckRouteTicket, Bool.and_eq_true, beq_iff_eq] at good
  exact original328_transfer_of_donor_bank good.1.1 good.1.2
    (List.contains_iff_mem.mp good.2) bankChecked source

#print axioms original328_donor_of_route_ticket

end FiniteTopology.WeakDeletionAddSixNoBeat
