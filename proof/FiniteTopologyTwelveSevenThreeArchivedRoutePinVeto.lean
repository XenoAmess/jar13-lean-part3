module

public import FiniteTopologyTwelveSevenThreeArchivedRoutePinnedCoverage

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

open TwelveDeepSevenFour

private theorem rowHasNonmarkedBeat_false_of_irreducibleAt {n : Nat}
    {rows : Rows} {pin : Fin n} (irreducible : irreducibleAt rows pin = true) :
    rowHasNonmarkedBeat n rows pin = false := by
  have beatFree : ∀ y d : Fin n, y ≠ pin → d ≠ pin → ¬ labelBeat rows y d :=
    of_decide_eq_true irreducible
  cases found : rowHasNonmarkedBeat n rows pin
  · rfl
  · exfalso
    unfold rowHasNonmarkedBeat at found
    obtain ⟨y, yListed, dominators⟩ := List.any_eq_true.mp found
    obtain ⟨d, dListed, dominates⟩ := List.any_eq_true.mp dominators
    have yAway : y ≠ pin := by simpa using (List.mem_filter.mp yListed).2
    have dAway : d ≠ pin := by simpa using (List.mem_filter.mp dListed).2
    exact beatFree y d yAway dAway ((rowBeatWith_iff rows y d).mp dominates)

/-- A beat between two unmarked points rules out the original candidate test. -/
theorem markedCandidateCheck_false_of_rowHasNonmarkedBeat {n : Nat}
    {parent : Rows} {mark : Fin n} {inserted : DownUpDescriptor}
    (veto : rowHasNonmarkedBeat (n + 1) (appendDownUp n parent inserted) mark.castSucc = true) :
    markedCandidateCheck n parent mark inserted = false := by
  cases accepted : markedCandidateCheck n parent mark inserted
  · rfl
  · exfalso
    unfold markedCandidateCheck at accepted
    have irreducible := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1
    exact Bool.false_ne_true ((rowHasNonmarkedBeat_false_of_irreducibleAt irreducible).symm.trans veto)

/-- Check one old parent and one designated mark, testing the row veto first. -/
def checkRegrowthPinVeto (parent : Rows) (routes : List IndexedRoute) (mark : Fin 11) : Bool :=
  let keys := parentRouteKeys parent routes
  (beatInsertionDescriptorsAt 11 parent mark).all fun inserted =>
    keys.contains (candidateKey parent mark inserted) ||
      rowHasNonmarkedBeat 12 (appendDownUp 11 parent inserted) mark.castSucc ||
        !(markedCandidateCheck 11 parent mark inserted)

theorem checkRegrowthPinVeto_sound {parent : Rows} {routes : List IndexedRoute}
    {mark : Fin 11} (checked : checkRegrowthPinVeto parent routes mark = true) :
    (beatInsertionDescriptorsAt 11 parent mark).all (fun inserted =>
      (parentRouteKeys parent routes).contains (candidateKey parent mark inserted) ||
        !(markedCandidateCheck 11 parent mark inserted)) = true := by
  unfold checkRegrowthPinVeto at checked
  apply List.all_eq_true.mpr
  intro inserted listed
  have accepted := List.all_eq_true.mp checked inserted listed
  cases veto : rowHasNonmarkedBeat 12 (appendDownUp 11 parent inserted) mark.castSucc
  · simpa only [veto, Bool.or_false] using accepted
  · simp only [markedCandidateCheck_false_of_rowHasNonmarkedBeat veto, Bool.not_false, Bool.or_true]

/-- Order certificates and separate pin checks assemble into historical coverage. -/
theorem checkRegrowthRoster_of_pin_veto {parents : List Rows} {routes : List IndexedRoute}
    (orders : ∀ parent ∈ parents, orderCheck 11 parent = true)
    (pins : ∀ parent ∈ parents, ∀ mark : Fin 11, checkRegrowthPinVeto parent routes mark = true) :
    checkRegrowthRoster parents routes = true := by
  apply checkRegrowthRoster_of_pinned
  unfold checkRegrowthRosterPinned
  apply List.all_eq_true.mpr
  intro parent listed
  apply Bool.and_eq_true_iff.mpr
  refine ⟨orders parent listed, List.all_eq_true.mpr ?_⟩
  intro mark _
  exact checkRegrowthPinVeto_sound (pins parent listed mark)

#print axioms markedCandidateCheck_false_of_rowHasNonmarkedBeat
#print axioms checkRegrowthPinVeto_sound
#print axioms checkRegrowthRoster_of_pin_veto

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
