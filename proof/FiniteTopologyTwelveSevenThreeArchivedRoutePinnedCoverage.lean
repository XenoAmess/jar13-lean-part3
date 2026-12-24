module

public import FiniteTopologyTwelveSevenThreeArchivedRouteListCoverage
public import FiniteTopologyShallowSevenSixMarkedDominatorDescriptors

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

open TwelveDeepSevenFour

/-- Test the descriptors whose specified ordinary beat dominator is the marked label. -/
def checkRegrowthRosterPinned (parents : List Rows) (routes : List IndexedRoute) : Bool :=
  parents.all fun parent =>
    let keys := parentRouteKeys parent routes
    orderCheck 11 parent &&
      (List.finRange 11).all fun mark =>
        (beatInsertionDescriptorsAt 11 parent mark).all fun inserted =>
          keys.contains (candidateKey parent mark inserted) ||
          !(markedCandidateCheck 11 parent mark inserted)

private theorem insertionWith_of_dominatorCheck {n : Nat} {parent : Rows}
    {mark : Fin n} {inserted : DownUpDescriptor}
    (admissible : inserted.Admissible n parent)
    (dominator : markedDominatorCheck n parent mark inserted = true) :
    inserted.IsBeatInsertionWith parent mark := by
  obtain ⟨_, _, _, _, across⟩ := admissible
  unfold markedDominatorCheck at dominator
  rw [Bool.or_eq_true] at dominator
  rcases dominator with lower | upper
  · have equal : inserted.below = extensionPrincipalLower n parent mark := eq_of_beq lower
    have principal (i : Fin n) :
        inserted.below.testBit i = true ↔ i = mark ∨ strict parent i mark = true := by
      rw [equal]
      exact testBit_principalLower parent mark i
    exact Or.inr ⟨principal, fun i above => across mark i ((principal mark).mpr (Or.inl rfl)) above⟩
  · have equal : inserted.above = extensionPrincipalUpper n parent mark := eq_of_beq upper
    have principal (i : Fin n) :
        inserted.above.testBit i = true ↔ mark = i ∨ strict parent mark i = true := by
      rw [equal]
      exact testBit_principalUpper parent mark i
    exact Or.inl ⟨principal, fun i below => across i mark below ((principal mark).mpr (Or.inl rfl))⟩

/-- The pinned descriptor check supplies the original archive coverage requirement. -/
theorem checkRegrowthRoster_of_pinned {parents : List Rows} {routes : List IndexedRoute}
    (checked : checkRegrowthRosterPinned parents routes = true) :
    checkRegrowthRoster parents routes = true := by
  apply checkRegrowthRoster_of_list
  unfold checkRegrowthRosterPinned at checked
  unfold checkRegrowthRosterList
  apply List.all_eq_true.mpr
  intro parent listed
  obtain ⟨order, pins⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked parent listed)
  apply List.all_eq_true.mpr
  intro inserted descriptorListed
  apply List.all_eq_true.mpr
  intro mark pinListed
  cases dominator : markedDominatorCheck 11 parent mark inserted
  · simp only [Bool.not_false, Bool.true_or]
  · have admissible := (beatInsertionDescriptors_sound (orderCheck_sound order) descriptorListed).1
    have specified := insertionWith_of_dominatorCheck admissible dominator
    have inPinned := mem_beatInsertionDescriptorsAt_of_admissible admissible specified
    have checks := List.all_eq_true.mp pins mark pinListed
    simpa only [dominator, Bool.not_true, Bool.false_or] using List.all_eq_true.mp checks inserted inPinned

#print axioms checkRegrowthRoster_of_pinned

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
