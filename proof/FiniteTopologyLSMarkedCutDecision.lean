module

public import FiniteTopologyLSMarkedCatalogueSeedCheck
public import FiniteTopologyBeatDescriptorEnumeration
public import FiniteTopologyComparabilityGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

@[expose] public section


namespace FiniteTopology.MarkedOrder

open Topology

theorem comparabilityPath_iff {P : Type*} [PartialOrder P] (a b : P) :
    (comparabilityGraph P).Reachable a b ↔
      Relation.ReflTransGen (fun x y : P => x ≤ y ∨ y ≤ x) a b := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ edge prior => exact prior.tail (edge.imp le_of_lt le_of_lt)
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ edge prior =>
      rcases edge with forward | backward
      · rcases eq_or_lt_of_le forward with same | proper
        · rwa [← same]
        · exact prior.tail (Or.inl proper)
      · rcases eq_or_lt_of_le backward with same | proper
        · rwa [same]
        · exact prior.tail (Or.inr proper)

local instance {n : Nat} {row : Rows} (order : StrictOrder n row) :
    Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {row : Rows} (order : StrictOrder n row) :
    DecidableEq (CategoryOrder order) := inferInstanceAs (DecidableEq (Fin n))

local instance {n : Nat} {row : Rows} (order : StrictOrder n row) : DecidableLT (CategoryOrder order) :=
  fun x y => by
    change Decidable (strict row (show Fin n from x) (show Fin n from y) = true)
    infer_instance

/-- The connected component of the marked vertex covers the entire finite order. -/
def markedConnectedCheck {n : Nat} {row : Rows} (order : StrictOrder n row)
    (mark : CategoryOrder order) : Bool :=
  decide (∀ x, (comparabilityGraph (CategoryOrder order)).Reachable x mark)

theorem markedConnectedCheck_iff {n : Nat} {row : Rows} (order : StrictOrder n row)
    (mark : CategoryOrder order) :
    markedConnectedCheck order mark = true ↔ orderComponentCount (CategoryOrder order) = 1 := by
  simp only [markedConnectedCheck, decide_eq_true_eq, comparabilityPath_iff,
    orderComponentCount_eq_one_iff_connected mark]

/-- Restrict the relation to the first n vertices, deleting the last vertex. -/
def lastCutRows (n : Nat) (row : Rows) : Rows :=
  List.ofFn fun i : Fin n =>
    extensionMask (fun j => if bounded : j < n then
      strict row i.castSucc (Fin.castSucc ⟨j,bounded⟩) else false) n

theorem strict_lastCutRows {n : Nat} (row : Rows) (i j : Fin n) :
    strict (lastCutRows n row) i j = strict row i.castSucc j.castSucc := by
  simp [strict,lastCutRows,List.getElem?_eq_getElem,List.getElem_ofFn,
    testBit_extensionMask,i.isLt,j.isLt]

theorem lastCutOrder {n : Nat} {row : Rows} (order : StrictOrder (n+1) row) :
    StrictOrder n (lastCutRows n row) := by
  refine ⟨fun i => ?_,fun i j k first second => ?_⟩
  · rw [strict_lastCutRows]
    exact order.irrefl i.castSucc
  · rw [strict_lastCutRows] at first second ⊢
    exact order.trans i.castSucc j.castSucc k.castSucc first second

theorem lastCutFits_lastCutRows (n : Nat) (row : Rows) :
    lastCutFits n row (lastCutRows n row) = true := by
  unfold lastCutFits
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  rw [strict_lastCutRows]
  change (strict row (i : Nat) (j : Nat) == strict row (i : Nat) (j : Nat)) = true
  exact beq_self_eq_true _

#print axioms markedConnectedCheck_iff
#print axioms lastCutOrder
#print axioms lastCutFits_lastCutRows

end FiniteTopology.MarkedOrder