module

public import FiniteTopologyTwelveSevenIrreducibleCoreCuts
public import FiniteTopologyTwelveSevenIrreducibleMappedRoutes
import all FiniteTopologyTwelveSevenThreeArchivedRouteFramework
import all FiniteTopologyTwelveOrdinarySevenThreeConditionalCatalogue
import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
open Topology TwelveDeepSevenFour
open private markedIso swapToLast_mark orderOfRepresentative route_of_coverage
  from FiniteTopologyTwelveSevenThreeArchivedRouteFramework
open private restrictedOrderIso TwelveOrdinarySevenThree.represented_row_realized
  from FiniteTopologyTwelveOrdinarySevenThreeConditionalCatalogue

namespace IrreducibleRoutes

abbrev candidatePairs := _root_.FiniteTopology.TwelveOrdinarySevenBeatfulFirstEndPoints.representatives

def Promotes (parent : Rows) (mark : Fin 11) (ins : DownUpDescriptor) : Prop :=
  ∀ (source : StrictOrder 12 (appendDownUp 11 parent ins)) (b : Nat),
    4 ≤ b → b ≤ 5 →
    HasOrdinaryCategory (WithLowerSet (CategoryOrder source)) 7 →
    HasOrdinaryCategory (WithLowerSet {p : CategoryOrder source // p ≠ mark.castSucc}) b →
    ∃ pair ∈ candidatePairs, ∃ model : StrictOrder 12 pair.1.row,
      ∃ iso : CategoryOrder model ≃o CategoryOrder source, iso (Fin.last 11) = mark.castSucc

inductive Slot where
  | candidate (i : Nat)
  | sourceEight (core : Rows) (labels : Array Nat)
  | targetSeven (core : Rows) (labels : Array Nat)
  | targetThree

def consistent (e : IndexedRoute) (s : Slot) : Bool :=
  match s with
  | .candidate i =>
    match mapped[i]? with
    | some item => candidateKey item.parent item.mark item.inserted == e.1.key
    | none => false
  | .sourceEight core labels =>
    coreCheck bankEight 12 (appendDownUp 11 e.1.parent e.1.inserted) core labels
  | .targetSeven core labels =>
    match e.1.disposition with
    | .denied target _ => coreCheck bankSeven 11 target core labels
    | .realized _ _ => false
  | .targetThree =>
    match e.1.disposition with
    | .denied _ _ => false
    | .realized _ _ => true

def fitted : List IndexedRoute → List Slot → Bool
  | [], [] => true
  | e :: es, s :: ss => consistent e s && fitted es ss
  | _, _ => false

theorem from_mapped {e : IndexedRoute} {item : Item}
    (member : item ∈ mapped) (same : candidateKey item.parent item.mark item.inserted = e.1.key) :
    Promotes e.1.parent e.1.mark e.1.inserted := by
  have fields : item.parent = e.1.parent ∧ item.mark.val = e.1.mark.val ∧
      item.inserted.below = e.1.inserted.below ∧ item.inserted.above = e.1.inserted.above := by
    simpa only [Route.key, candidateKey, Prod.mk.injEq] using same
  obtain ⟨base, markVal, lo, hi⟩ := fields
  have desc : item.inserted = e.1.inserted := by
    rcases h : item.inserted with ⟨l, r⟩
    rcases g : e.1.inserted with ⟨a, b⟩
    simp only [h, g] at lo hi
    cases lo; cases hi; rfl
  rw [← base, ← Fin.ext markVal, ← desc]
  exact fun source _ _ _ _ _ => mapped_all item member source

theorem consistent_sound {e : IndexedRoute} {s : Slot} {targets : Array Rows}
    (old : dispositionCheck targets e = true) (bound : consistent e s = true) :
    Promotes e.1.parent e.1.mark e.1.inserted := by
  cases s with
  | candidate i =>
    cases hit : mapped[i]? with
    | none => simp [consistent, hit] at bound
    | some item =>
      simp only [consistent, hit, beq_iff_eq] at bound
      exact from_mapped (List.mem_of_getElem? hit) bound
  | sourceEight core labels =>
    intro source b _ _ before _
    exact False.elim (reject (bank := bankEight) K8B00.denies bound source before.1)
  | targetSeven core labels =>
    intro source b low high _ after
    cases branch : e.1.disposition with
    | realized row p => simp [consistent, branch] at bound
    | denied target reinsertion =>
      simp only [consistent, branch] at bound
      simp only [dispositionCheck, branch, Bool.and_eq_true] at old
      obtain ⟨⟨⟨_, valid⟩, validIns⟩, relabel⟩ := old
      let targetOrder := orderCheck_sound valid
      let extended := orderCheck_sound validIns
      obtain ⟨iso, fixed⟩ := markedIso source extended relabel
        (a := e.1.mark.castSucc) (b := Fin.last 11) (swapToLast_mark e.1.mark)
      let move := (appendDownUpDeleteLastOrderIso targetOrder extended).trans
        (restrictedOrderIso iso fixed).symm
      have cover := (after.of_homeomorph (lowerSetHomeomorph move)).1
      exact False.elim (reject lower_seven bound targetOrder (cover.extend (by omega) (by omega)))
  | targetThree =>
    intro source b low _ _ after
    cases branch : e.1.disposition with
    | denied target ins => simp [consistent, branch] at bound
    | realized row p =>
      simp only [dispositionCheck, branch, Bool.and_eq_true] at old
      obtain ⟨⟨member, relabel⟩, fixed⟩ := old
      have listed := List.contains_iff_mem.mp member
      let model := orderOfRepresentative listed
      obtain ⟨iso, atMark⟩ := markedIso source model relabel
        (a := e.1.mark.castSucc) (b := Fin.last 11) (beq_iff_eq.mp fixed)
      obtain ⟨_, finite, _, realized⟩ := TwelveOrdinarySevenThree.represented_row_realized listed model
      let S := ofRows model (Fin.last 11)
      let : Finite S.Point := finite
      let : Fintype S.Point := Fintype.ofFinite _
      let : DecidableEq S.Point := Classical.decEq _
      have got := after.of_homeomorph (lowerSetHomeomorph (restrictedOrderIso iso atMark).symm)
      have no : b = 3 := got.unique realized.holds.2.2.1
      omega

theorem all_fitted {entries : List IndexedRoute} {slots : List Slot} {targets : Array Rows}
    (old : entries.all (dispositionCheck targets) = true) (ok : fitted entries slots = true) :
    ∀ e ∈ entries, Promotes e.1.parent e.1.mark e.1.inserted := by
  induction entries generalizing slots with
  | nil => simp
  | cons e es ih =>
    cases slots with
    | nil => simp [fitted] at ok
    | cons s ss =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp old
      intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact consistent_sound first head
      · exact ih rest tail x mem

def Covers (parents : List Rows) : Prop :=
  ∀ {parent : Rows}, parent ∈ parents → ∀ {mark : Fin 11} {ins : DownUpDescriptor},
    (mark, ins) ∈ markedParentRegrowth 11 parent → Promotes parent mark ins

theorem covers_of_fitted {parents : List Rows} {entries : List IndexedRoute}
    {slots : List Slot} {targets : Array Rows}
    (coverage : checkRegrowthRoster parents entries = true)
    (old : entries.all (dispositionCheck targets) = true)
    (ok : fitted entries slots = true) : Covers parents := by
  intro parent listed mark ins generated
  obtain ⟨e, mem, hp, hm, hi⟩ := route_of_coverage coverage listed generated
  rw [← hp, ← hm, ← hi]
  exact all_fitted old ok e mem

theorem covers_append {p q : List Rows} (hp : Covers p) (hq : Covers q) : Covers (p ++ q) := by
  intro parent listed mark ins generated
  exact (List.mem_append.mp listed).elim (fun h => hp h generated) (fun h => hq h generated)

#print axioms consistent_sound
#print axioms covers_of_fitted
#print axioms covers_append
end IrreducibleRoutes
end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
