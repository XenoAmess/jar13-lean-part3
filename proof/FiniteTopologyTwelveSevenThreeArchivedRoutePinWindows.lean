module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

open TwelveDeepSevenFour

def descriptorVeto (parent : Rows) (keys : List (Rows × Nat × Nat × Nat))
    (pin : Fin 11) (inserted : DownUpDescriptor) : Bool :=
  keys.contains (candidateKey parent pin inserted) ||
    rowHasNonmarkedBeat 12 (appendDownUp 11 parent inserted) pin.castSucc ||
      !(markedCandidateCheck 11 parent pin inserted)

def checkPinWindow (parent : Rows) (routes : List IndexedRoute) (pin : Fin 11)
    (first width : Nat) : Bool :=
  let keys := parentRouteKeys parent routes
  (((beatInsertionDescriptorsAt 11 parent pin).drop first).take width).all
    (fun inserted => descriptorVeto parent keys pin inserted)

def checkPinTail (parent : Rows) (routes : List IndexedRoute) (pin : Fin 11) (first : Nat) : Bool :=
  let keys := parentRouteKeys parent routes
  ((beatInsertionDescriptorsAt 11 parent pin).drop first).all
    (fun inserted => descriptorVeto parent keys pin inserted)

/-- Adjacent input windows cover the original suffix. -/
theorem checkPinTail_of_window {parent : Rows} {routes : List IndexedRoute}
    {pin : Fin 11} {first width : Nat}
    (window : checkPinWindow parent routes pin first width = true)
    (tail : checkPinTail parent routes pin (first + width) = true) :
    checkPinTail parent routes pin first = true := by
  unfold checkPinWindow at window
  unfold checkPinTail at tail ⊢
  rw [← List.drop_drop (i := width) (j := first)] at tail
  have allSplit := congrArg
    (fun ds => ds.all (fun inserted => descriptorVeto parent (parentRouteKeys parent routes) pin inserted))
    (List.take_append_drop width ((beatInsertionDescriptorsAt 11 parent pin).drop first))
  simp only [List.all_append, window, tail, Bool.true_and] at allSplit
  exact allSplit.symm

/-- Coverage of the full ordered list supplies the original check. -/
theorem checkRegrowthPinVeto_of_tail {parent : Rows} {routes : List IndexedRoute}
    {pin : Fin 11} (tail : checkPinTail parent routes pin 0 = true) :
    checkRegrowthPinVeto parent routes pin = true := by
  simpa only [checkPinTail, checkRegrowthPinVeto, List.drop_zero, descriptorVeto] using tail

#print axioms checkPinTail_of_window
#print axioms checkRegrowthPinVeto_of_tail

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
