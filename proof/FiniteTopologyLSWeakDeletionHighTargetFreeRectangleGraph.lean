module

public import FiniteTopologyLSWeakDeletionHighTargetPartitionCheck
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions

@[expose] public section

/-! A direct finite rectangle check for the categorical-open partition bound. -/
namespace FiniteTopology.HighTarget

open Topology
universe u

def topLabels (n : Nat) (rows : Rows) : List (Fin n) :=
  (List.finRange n).filter (fun a => row rows a == 0)

def topLabel (n : Nat) (rows : Rows) (i : Fin (topLabels n rows).length) : Fin n :=
  (topLabels n rows).get i

def minimalCheck {n : Nat} (rows : Rows) (p : Fin n) : Bool :=
  (List.finRange n).all (fun q => !strict rows q p)

def freeCheck {n : Nat} (rows : Rows) (p a : Fin n) : Bool :=
  (List.finRange n).all (fun z => !(strict rows p z && strict rows z a))

def rectangleCheck {n : Nat} (rows : Rows) (a b : Fin n) : Bool :=
  (List.finRange n).any fun p =>
    minimalCheck rows p && ((strict rows p a && strict rows p b) &&
      (freeCheck rows p a && (List.finRange n).any fun q =>
        (p != q) && (strict rows q a && strict rows q b)))

def rectangleEdge {n : Nat} (rows : Rows) (a b : Fin n) : Bool :=
  decide (a < b) && (rectangleCheck rows a b || rectangleCheck rows b a)

def rectanglePairs (n : Nat) (rows : Rows) : List
    (Fin (topLabels n rows).length × Fin (topLabels n rows).length) :=
  let vertices := List.finRange (topLabels n rows).length
  vertices.flatMap fun i =>
    (vertices.filter (fun j => rectangleEdge rows (topLabel n rows i) (topLabel n rows j))).map (fun j => (i,j))

def rectangleGroups (n : Nat) (rows : Rows) : List (List (Fin (topLabels n rows).length)) :=
  (rectanglePairs n rows).map (fun pair => [pair.1,pair.2])

/-- Check whether the conserved free-edge rectangles obstruct every
assignment of the maximal vertices to the proposed chart slots. -/
def rectanglePartitionCheck (slots n : Nat) (rows : Rows) : Bool :=
  chartPartitionCheck slots (rectangleGroups n rows)

theorem top_label_isMax {n : Nat} {rows : Rows} (order : StrictOrder n rows)
    (i : Fin (topLabels n rows).length) : IsMax (show CategoryOrder order from topLabel n rows i) := by
  have member := List.get_mem (topLabels n rows) i
  have zero : row rows (topLabel n rows i) = 0 :=
    beq_iff_eq.mp (List.mem_filter.mp member).2
  apply isMax_iff_forall_not_lt.mpr
  intro j rel
  change strict rows (topLabel n rows i) (show Fin n from j) = true at rel
  change (row rows (topLabel n rows i)).testBit (show Fin n from j) = true at rel
  rw [zero] at rel
  simp at rel

theorem rectangleOrientationBlocks {n : Nat} {rows : Rows} (order : StrictOrder n rows)
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    (diagram : WeakDeletionOrderRetract x (CategoryOrder order)) (weak : IsWeakPoint x)
    {a b : Fin n} (different : a ≠ b) (high : IsMax (show CategoryOrder order from a))
    (checked : rectangleCheck rows a b = true) {U : Set (WithLowerSet P)}
    (first : WithLowerSet.toLowerSet (diagram.toSource a) ∈ U)
    (second : WithLowerSet.toLowerSet (diagram.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  obtain ⟨p,_,witness⟩ := List.any_eq_true.mp checked
  obtain ⟨minTest, rest⟩ := Bool.and_eq_true_iff.mp witness
  obtain ⟨pqLows, clearOther⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨pa,pb⟩ := Bool.and_eq_true_iff.mp pqLows
  obtain ⟨clear, other⟩ := Bool.and_eq_true_iff.mp clearOther
  obtain ⟨q,_,qTest⟩ := List.any_eq_true.mp other
  obtain ⟨notSame, lowQ⟩ := Bool.and_eq_true_iff.mp qTest
  obtain ⟨qa,qb⟩ := Bool.and_eq_true_iff.mp lowQ
  have pointMin : IsMin (show CategoryOrder order from p) := by
    apply isMin_iff_forall_not_lt.mpr
    intro z low
    have rejected := List.all_eq_true.mp minTest (show Fin n from z) (List.mem_finRange _)
    change strict rows (show Fin n from z) p = true at low
    simp [low] at rejected
  have noBetween (z : CategoryOrder order) : ¬ ((show CategoryOrder order from p) < z ∧ z < (show CategoryOrder order from a)) := by
    intro goes
    have rejected := List.all_eq_true.mp clear (show Fin n from z) (List.mem_finRange _)
    have pz : strict rows p (show Fin n from z) = true := goes.1
    have za : strict rows (show Fin n from z) a = true := goes.2
    simp [pz, za] at rejected
  have distinct : p ≠ q := bne_iff_ne.mp notSame
  have pb' : (show CategoryOrder order from p) < (show CategoryOrder order from b) := pb
  have qa' : (show CategoryOrder order from q) < (show CategoryOrder order from a) := qa
  have qb' : (show CategoryOrder order from q) < (show CategoryOrder order from b) := qb
  exact diagram.not_categoricalOpen_free_edge_rectangle weak distinct
    different pointMin high pa pb'.le qa'.le qb'.le noBetween first second

private theorem rectanglePair_checked {n : Nat} {rows : Rows}
    {pair : Fin (topLabels n rows).length × Fin (topLabels n rows).length}
    (listed : pair ∈ rectanglePairs n rows) :
    rectangleEdge rows (topLabel n rows pair.1) (topLabel n rows pair.2) = true := by
  obtain ⟨i,_,others⟩ := List.mem_flatMap.mp listed
  obtain ⟨j,kept,rfl⟩ := List.mem_map.mp others
  exact (List.mem_filter.mp kept).2

/-- Each tested rectangle excludes one pair of tips from any source
categorical open. The resulting finite partition check gives the claimed
ordinary source lower bound with an actual weak point and retract. -/
theorem source_gt_of_rectanglePartitionCheck {n slots : Nat} {rows : Rows}
    (checked : rectanglePartitionCheck slots n rows = true) (order : StrictOrder n rows)
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    (diagram : WeakDeletionOrderRetract x (CategoryOrder order)) (weak : IsWeakPoint x)
    {a : Nat} (before : HasOrdinaryCategory (WithLowerSet P) a) : slots < a := by
  classical
  by_contra! small
  obtain ⟨U, categorical, covers⟩ := before.1
  let vertex (i : Fin (topLabels n rows).length) := WithLowerSet.toLowerSet (diagram.toSource (topLabel n rows i))
  choose label belongs using fun i => covers (vertex i)
  obtain ⟨group, listGroup, chart, sameColor⟩ := chartPartitionCheck_sound checked
    (fun i => Fin.castLE small (label i))
  obtain ⟨pair, listed, rfl⟩ := List.mem_map.mp listGroup
  have both : label pair.1 = label pair.2 := Fin.ext (congrArg (fun i : Fin slots => i.val)
    ((sameColor pair.1 (by simp)).trans (sameColor pair.2 (by simp)).symm))
  have first := belongs pair.1
  have second : vertex pair.2 ∈ U (label pair.1) := by simpa only [both] using belongs pair.2
  obtain ⟨compare, orientation⟩ := Bool.and_eq_true_iff.mp (rectanglePair_checked listed)
  have different : topLabel n rows pair.1 ≠ topLabel n rows pair.2 := (of_decide_eq_true compare).ne
  rcases Bool.or_eq_true_iff.mp orientation with oriented | reversed
  · exact rectangleOrientationBlocks order diagram weak different (top_label_isMax order pair.1)
      oriented first second (categorical _)
  · exact rectangleOrientationBlocks order diagram weak different.symm (top_label_isMax order pair.2)
      reversed second first (categorical _)

#print axioms source_gt_of_rectanglePartitionCheck

end FiniteTopology.HighTarget
