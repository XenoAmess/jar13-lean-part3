module

public import FiniteTopologyTwelveOrdinarySevenThreeConditionalCatalogue
public import FiniteTopologyLSMarkedWeakInsertionReverse
import all FiniteTopologyTwelveOrdinarySevenThreeConditionalCatalogue
import Batteries.Tactic.OpenPrivate
import Std.Data.HashSet.Lemmas

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 24000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

open TwelveDeepSevenFour
open private restrictedOrderIso from FiniteTopologyTwelveOrdinarySevenThreeConditionalCatalogue

inductive Disposition where
  | denied (target : Rows) (reinsertion : DownUpDescriptor)
  | realized (model : Rows) (relabel : List Nat)

structure Route where
  parent : Rows
  mark : Fin 11
  inserted : DownUpDescriptor
  disposition : Disposition

abbrev IndexedRoute := Route × Nat

def permValue (p : List Nat) (i : Nat) : Nat := p[i]?.getD 0

def permutationCheck (n : Nat) (raw model : Rows) (p : List Nat) : Bool :=
  decide (∀ i : Fin n, permValue p i < n) &&
  decide (∀ i j : Fin n, permValue p i = permValue p j → i = j) &&
  decide (∀ i j : Fin n, strict raw i j = strict model (permValue p i) (permValue p j))

private theorem markedIso {n : Nat} {raw target : Rows} {p : List Nat}
    (source : StrictOrder n raw) (model : StrictOrder n target)
    (check : permutationCheck n raw target p = true)
    {a b : Fin n} (mark : p[a.val]?.getD 0 = b.val) :
    ∃ iso : CategoryOrder source ≃o CategoryOrder model, iso a = b := by
  simp only [permutationCheck, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨bounded, injective⟩, compatible⟩ := check
  let f (i : Fin n) : Fin n := ⟨permValue p i, bounded i⟩
  have inj : Function.Injective f := fun i j same => injective i j (congrArg Fin.val same)
  let e := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨⟨e, ?_⟩, Fin.ext mark⟩
  intro i j
  let iLabel : Fin n := i
  let jLabel : Fin n := j
  change (e iLabel = e jLabel ∨ strict target (f iLabel) (f jLabel) = true) ↔
    (iLabel = jLabel ∨ strict raw iLabel jLabel = true)
  have equal : e iLabel = e jLabel ↔ iLabel = jLabel := e.apply_eq_iff_eq
  have edge : strict raw iLabel jLabel = strict target (f iLabel) (f jLabel) :=
    compatible iLabel jLabel
  simp only [equal, edge]

def swapToLast (mark : Fin 11) : List Nat :=
  (List.range 12).map fun i => if i = mark.val then 11 else if i = 11 then mark.val else i

private theorem swapToLast_mark (mark : Fin 11) : (swapToLast mark)[mark.val]?.getD 0 = 11 := by
  simp [swapToLast, List.getElem?_map, List.getElem?_range, show mark.val < 12 by omega]

private theorem orderOfRepresentative {row : Rows} (member : row ∈ representatives) :
    StrictOrder 12 row := by
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact TwelveOrdinarySevenThree.TwelveSevenThreeRealization0.order
  · exact TwelveOrdinarySevenThree.TwelveSevenThreeRealization1.order

/-- Validate an archived route using its exact old target ordinal or marked relabeling. -/
def dispositionCheck (targets : Array Rows) (entry : IndexedRoute) : Bool :=
  let route := entry.1
  let raw := appendDownUp 11 route.parent route.inserted
  match route.disposition with
  | .denied target reinsertion =>
    let returned := appendDownUp 11 target reinsertion
    ((targets[entry.2]? == some target) && orderCheck 11 target && orderCheck 12 returned) &&
      permutationCheck 12 raw returned (swapToLast route.mark)
  | .realized model relabel =>
    (representatives.contains model && permutationCheck 12 raw model relabel) &&
      (relabel[route.mark.val]?.getD 0 == 11)

private theorem disposition_sound {targets : Array Rows} {entry : IndexedRoute}
    (checked : dispositionCheck targets entry = true)
    (source : StrictOrder 12 (appendDownUp 11 entry.1.parent entry.1.inserted)) :
    (∃ row ∈ targets.toList, ∃ target : StrictOrder 11 row,
      Nonempty (CategoryOrder target ≃o {p : CategoryOrder source // p ≠ entry.1.mark.castSucc})) ∨
    (∃ row ∈ representatives, ∃ model : StrictOrder 12 row,
      ∃ iso : CategoryOrder model ≃o CategoryOrder source,
        iso (Fin.last 11) = entry.1.mark.castSucc) := by
  cases branch : entry.1.disposition with
  | denied target reinsertion =>
    simp only [dispositionCheck, branch, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨lookup, targetCheck⟩, extendedCheck⟩, relabel⟩ := checked
    have inBank : target ∈ targets.toList := by
      exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? (beq_iff_eq.mp lookup))
    let targetOrder := orderCheck_sound targetCheck
    let extendedOrder := orderCheck_sound extendedCheck
    obtain ⟨iso, atMark⟩ := markedIso source extendedOrder relabel
      (a := entry.1.mark.castSucc) (b := Fin.last 11) (swapToLast_mark entry.1.mark)
    exact Or.inl ⟨target, inBank, targetOrder,
      ⟨(appendDownUpDeleteLastOrderIso targetOrder extendedOrder).trans
        (restrictedOrderIso iso atMark).symm⟩⟩
  | realized row p =>
    simp only [dispositionCheck, branch, Bool.and_eq_true] at checked
    obtain ⟨⟨member, relabel⟩, fixed⟩ := checked
    have listed := List.contains_iff_mem.mp member
    let model := orderOfRepresentative listed
    obtain ⟨iso, atMark⟩ := markedIso source model relabel
      (a := entry.1.mark.castSucc) (b := Fin.last 11) (beq_iff_eq.mp fixed)
    have keeps : iso.symm (Fin.last 11) = entry.1.mark.castSucc :=
      (congrArg (fun z : CategoryOrder model => iso.symm z) atMark.symm).trans
        (iso.symm_apply_apply (show CategoryOrder source from entry.1.mark.castSucc))
    exact Or.inr ⟨row, listed, model, iso.symm, keeps⟩

def candidateKey (parent : Rows) (mark : Fin 11) (inserted : DownUpDescriptor) :
    Rows × Nat × Nat × Nat :=
  (parent, mark.val, inserted.below, inserted.above)

def Route.key (route : Route) : Rows × Nat × Nat × Nat :=
  candidateKey route.parent route.mark route.inserted

def checkRegrowthRoster (parents : List Rows) (routes : List IndexedRoute) : Bool :=
  let keys := Std.HashSet.ofList (routes.map fun entry => entry.1.key)
  parents.all fun parent => (markedParentRegrowth 11 parent).all fun (mark, inserted) =>
    keys.contains (candidateKey parent mark inserted)

theorem checkRegrowthRoster_append (left right : List Rows) (routes : List IndexedRoute) :
    checkRegrowthRoster (left ++ right) routes =
      (checkRegrowthRoster left routes && checkRegrowthRoster right routes) := by
  simp only [checkRegrowthRoster, List.all_append]

private theorem route_of_coverage {parents : List Rows} {routes : List IndexedRoute}
    (covers : checkRegrowthRoster parents routes = true) {parent : Rows}
    (listed : parent ∈ parents) {mark : Fin 11} {inserted : DownUpDescriptor}
    (generated : (mark, inserted) ∈ markedParentRegrowth 11 parent) :
    ∃ entry ∈ routes, entry.1.parent = parent ∧ entry.1.mark = mark ∧ entry.1.inserted = inserted := by
  unfold checkRegrowthRoster at covers
  have found := List.all_eq_true.mp (List.all_eq_true.mp covers parent listed) _ generated
  have seen : candidateKey parent mark inserted ∈ routes.map (fun entry => entry.1.key) :=
    List.contains_iff_mem.mp (by simpa only [Std.HashSet.contains_ofList] using found)
  obtain ⟨entry, member, same⟩ := List.mem_map.mp seen
  have fields : entry.1.parent = parent ∧ entry.1.mark.val = mark.val ∧
      entry.1.inserted.below = inserted.below ∧ entry.1.inserted.above = inserted.above := by
    simpa only [Route.key, candidateKey, Prod.mk.injEq] using same
  obtain ⟨base, markVal, lo, hi⟩ := fields
  have descriptor : entry.1.inserted = inserted := by
    rcases eq : entry.1.inserted with ⟨l, h⟩
    rcases inserted with ⟨a, b⟩
    simp only [eq] at lo hi
    cases lo
    cases hi
    rfl
  exact ⟨entry, member, base, Fin.ext markVal, descriptor⟩

/-- Checked coverage and checked dispositions give the conditional route premise. -/
theorem parentRouteCases_of_checked {parents : List Rows} {entries : List IndexedRoute}
    {targets : Array Rows}
    (coverage : checkRegrowthRoster parents entries = true)
    (dispositions : entries.all (dispositionCheck targets) = true) :
    ParentRouteCases parents targets.toList := by
  intro parent listed mark inserted generated source
  obtain ⟨⟨⟨r, m, d, disp⟩, index⟩, member, belongs, atMark, descriptor⟩ :=
    route_of_coverage coverage listed generated
  change r = parent at belongs
  change m = mark at atMark
  change d = inserted at descriptor
  subst r
  subst m
  subst d
  exact disposition_sound (List.all_eq_true.mp dispositions _ member) source

theorem parentRouteCases_append {left right deniedTargets : List Rows}
    (a : ParentRouteCases left deniedTargets) (b : ParentRouteCases right deniedTargets) :
    ParentRouteCases (left ++ right) deniedTargets := by
  intro parent listed mark inserted generated source
  rcases List.mem_append.mp listed with earlier | later
  · exact a earlier generated source
  · exact b later generated source

#print axioms parentRouteCases_of_checked
#print axioms parentRouteCases_append

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
