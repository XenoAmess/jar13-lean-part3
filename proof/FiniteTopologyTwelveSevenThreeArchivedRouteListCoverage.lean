module

public import FiniteTopologyTwelveSevenThreeArchivedRouteFramework
public import FiniteTopologyBeatDescriptorEnumeration
import Std.Data.HashSet.Lemmas

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

open TwelveDeepSevenFour

/-- The original route keys belonging to one fixed parent. -/
def parentRouteKeys (parent : Rows) (routes : List IndexedRoute) : List (Rows × Nat × Nat × Nat) :=
  (routes.filter fun entry => entry.1.parent == parent).map fun entry => entry.1.key

/-- Test the exact descriptor and mark alternatives with a list lookup on this parent alone. -/
def checkRegrowthRosterList (parents : List Rows) (routes : List IndexedRoute) : Bool :=
  parents.all fun parent =>
    let keys := parentRouteKeys parent routes
    (beatInsertionDescriptors 11 parent).all fun inserted =>
      (List.finRange 11).all fun mark =>
        !(markedDominatorCheck 11 parent mark inserted) ||
        keys.contains (candidateKey parent mark inserted) ||
        !(markedCandidateCheck 11 parent mark inserted)

/-- A covered finite descriptor/mark test supplies the original coverage hypothesis. -/
theorem checkRegrowthRoster_of_list {parents : List Rows} {routes : List IndexedRoute}
    (checked : checkRegrowthRosterList parents routes = true) :
    checkRegrowthRoster parents routes = true := by
  unfold checkRegrowthRosterList at checked
  unfold checkRegrowthRoster
  apply List.all_eq_true.mpr
  intro parent listed
  apply List.all_eq_true.mpr
  rintro ⟨mark, inserted⟩ generated
  unfold markedParentRegrowth at generated
  obtain ⟨descriptor, descriptorListed, compatible⟩ := List.mem_flatMap.mp generated
  obtain ⟨pin, pinListed, pairEq⟩ := List.mem_map.mp compatible
  have pinEq : pin = mark := congrArg Prod.fst pairEq
  have descEq : descriptor = inserted := congrArg Prod.snd pairEq
  subst pin
  subst descriptor
  obtain ⟨inPins, qualified⟩ := List.mem_filter.mp pinListed
  obtain ⟨dominator, candidate⟩ := Bool.and_eq_true_iff.mp qualified
  have eachDescriptor := List.all_eq_true.mp checked parent listed
  have eachPin := List.all_eq_true.mp eachDescriptor inserted descriptorListed
  have accepted := List.all_eq_true.mp eachPin mark inPins
  have hit : (parentRouteKeys parent routes).contains (candidateKey parent mark inserted) = true := by
    simpa only [dominator, candidate, Bool.not_true, Bool.false_or, Bool.or_false] using accepted
  have inParentKeys := List.contains_iff_mem.mp hit
  obtain ⟨entry, inFilter, equal⟩ := List.mem_map.mp inParentKeys
  have included : entry ∈ routes := (List.mem_filter.mp inFilter).1
  have inAllKeys : candidateKey parent mark inserted ∈ routes.map (fun e => e.1.key) :=
    List.mem_map.mpr ⟨entry, included, equal⟩
  simpa only [Std.HashSet.contains_ofList] using (List.contains_iff_mem.mpr inAllKeys)

#print axioms checkRegrowthRoster_of_list

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
