module

public import FiniteTopologyTwelveSevenIrreducibleRouteTransfer

@[expose] public section
namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth.IrreducibleRoutes
open R490Irreducible (activeLabel targetLabel)

def relabelList (source target : Rows) (live : List Nat) (p : Array Nat) : Bool :=
  (p.size == live.length) && decide p.toList.Nodup &&
    p.toList.all (fun label => decide (label < live.length)) &&
    (List.finRange live.length).all (fun i => (List.finRange live.length).all (fun j =>
      strict source (activeLabel live i) (activeLabel live j) ==
        strict target (targetLabel live p i) (targetLabel live p j)))

def coreList (bank : List Rows) (n : Nat) (r core : Rows) (labels : Array Nat) : Bool :=
  ((orderCheck core.length core && ((greedyBeatCore r n (List.range n)).length == core.length)) &&
    relabelList r core (greedyBeatCore r n (List.range n)) labels) &&
    bank.contains core

def consistentList (e : IndexedRoute) (s : Slot) : Bool :=
  match s with
  | .candidate i =>
    match mapped[i]? with
    | some item => candidateKey item.parent item.mark item.inserted == e.1.key
    | none => false
  | .sourceEight core labels =>
    coreList bankEight 12 (appendDownUp 11 e.1.parent e.1.inserted) core labels
  | .targetSeven core labels =>
    match e.1.disposition with
    | .denied target _ => coreList bankSeven 11 target core labels
    | .realized _ _ => false
  | .targetThree =>
    match e.1.disposition with
    | .denied _ _ => false
    | .realized _ _ => true

def fittedList : List IndexedRoute → List Slot → Bool
  | [], [] => true
  | e :: es, s :: ss => consistentList e s && fittedList es ss
  | _, _ => false

theorem consistent_list (e : IndexedRoute) (s : Slot) : consistent e s = consistentList e s := by
  have same : coreCheck = coreList := by
    funext bank n r core labels
    simp only [coreCheck, coreList, relabelList, activeRelabelingCheck,
      R490Irreducible.activeRelabelingCheck, Array.all_toList]
  cases s with
  | candidate i => cases h : mapped[i]? <;> simp only [consistent, consistentList, h]
  | sourceEight a b => simp only [consistent, consistentList, same]
  | targetSeven a b => cases h : e.1.disposition <;> simp only [consistent, consistentList, h, same]
  | targetThree => cases h : e.1.disposition <;> simp only [consistent, consistentList, h]

theorem fitted_list (es : List IndexedRoute) (ss : List Slot) : fitted es ss = fittedList es ss := by
  induction es generalizing ss with
  | nil => cases ss <;> rfl
  | cons e es ih =>
    cases ss with
    | nil => rfl
    | cons s ss => simp only [fitted, fittedList, consistent_list, ih]

#print axioms fitted_list
end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth.IrreducibleRoutes
