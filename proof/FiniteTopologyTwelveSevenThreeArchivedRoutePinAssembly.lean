module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

open TwelveDeepSevenFour

def checkRegrowthPin (parent : Rows) (routes : List IndexedRoute) (mark : Fin 11) : Bool :=
  (beatInsertionDescriptorsAt 11 parent mark).all fun inserted =>
    (parentRouteKeys parent routes).contains (candidateKey parent mark inserted) ||
      !(markedCandidateCheck 11 parent mark inserted)

/-- The separate pin checks include the original designated dominator at every mark. -/
theorem checkRegrowthRoster_singleton_of_pins {parent : Rows} {routes : List IndexedRoute}
    (order : orderCheck 11 parent = true)
    (covered : (List.finRange 11).all (checkRegrowthPin parent routes) = true) :
    checkRegrowthRoster [parent] routes = true := by
  apply checkRegrowthRoster_of_pinned
  unfold checkRegrowthRosterPinned
  simp only [List.all_cons, List.all_nil, Bool.and_true, order, Bool.true_and]
  exact covered

#print axioms checkRegrowthRoster_singleton_of_pins

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
