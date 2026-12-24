module

public import FiniteTopologyLSWeakDeletionHighTargetFreeRectangleGraph

@[expose] public section

/-! Add the low-dimensional octahedral obstruction to the direct pair check. -/
namespace FiniteTopology.HighTarget

open Topology

universe u

def middleCheck {n : Nat} (rows : Rows) (i : Fin n) : Bool :=
  (List.finRange n).any (fun p => strict rows p i) &&
  (List.finRange n).any (fun p => strict rows i p)

def noComparableMiddle (n : Nat) (rows : Rows) : Bool :=
  let internal := (List.finRange n).filter (middleCheck rows)
  internal.all (fun i => internal.all (fun j => !strict rows i j))

def belowBoth {n : Nat} (rows : Rows) (x a b : Fin n) : Bool :=
  strict rows x a && strict rows x b

def commonPair {n : Nat} (rows : Rows) (a b : Fin n) : Bool :=
  (List.finRange n).any fun p => belowBoth rows p a b &&
    (List.finRange n).any fun q => decide (p < q) && belowBoth rows q a b

def octahedronCheck {n : Nat} (rows : Rows) (a b : Fin n) : Bool :=
  (List.finRange n).any fun i => belowBoth rows i a b &&
    (List.finRange n).any fun j => decide (i < j) &&
      (belowBoth rows j a b && commonPair rows i j)

def shapeEdge {n : Nat} (rows : Rows) (short : Bool) (a b : Fin n) : Bool :=
  decide (a < b) && ((rectangleCheck rows a b || rectangleCheck rows b a) ||
    (short && octahedronCheck rows a b))

def shapePairs (n : Nat) (rows : Rows) : List
    (Fin (topLabels n rows).length × Fin (topLabels n rows).length) :=
  let tips := List.finRange (topLabels n rows).length
  let short := noComparableMiddle n rows
  tips.flatMap fun i =>
    (tips.filter (fun j => shapeEdge rows short (topLabel n rows i) (topLabel n rows j))).map (fun j => (i,j))

/-- The finite chart coloring check uses both elementary pair obstructions. -/
def lowDimensionalPairPartitionCheck (slots n : Nat) (rows : Rows) : Bool :=
  chartPartitionCheck slots ((shapePairs n rows).map (fun pair => [pair.1,pair.2]))

private theorem noFourChain_of_checked {n : Nat} {rows : Rows} (order : StrictOrder n rows)
    (short : noComparableMiddle n rows = true) {p i j b : CategoryOrder order}
    (pi : p < i) (ij : i < j) (jb : j < b) : False := by
  let position (x : CategoryOrder order) : Fin n := x
  have internalI : middleCheck rows (position i) = true := Bool.and_eq_true_iff.mpr
    ⟨List.any_eq_true.mpr ⟨position p,List.mem_finRange _,pi⟩,
     List.any_eq_true.mpr ⟨position j,List.mem_finRange _,ij⟩⟩
  have internalJ : middleCheck rows (position j) = true := Bool.and_eq_true_iff.mpr
    ⟨List.any_eq_true.mpr ⟨position i,List.mem_finRange _,ij⟩,
     List.any_eq_true.mpr ⟨position b,List.mem_finRange _,jb⟩⟩
  let mids : List (Fin n) := (List.finRange n).filter (middleCheck rows)
  have first : position i ∈ mids := List.mem_filter.mpr ⟨List.mem_finRange _,internalI⟩
  have second : position j ∈ mids := List.mem_filter.mpr ⟨List.mem_finRange _,internalJ⟩
  have forbidden := List.all_eq_true.mp (List.all_eq_true.mp short _ first) _ second
  have points : strict rows (position i) (position j) = true := ij
  simp [points] at forbidden

private theorem octahedron_blocks {n : Nat} {rows : Rows} (order : StrictOrder n rows)
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    (diagram : WeakDeletionOrderRetract x (CategoryOrder order)) (weak : IsWeakPoint x)
    (short : noComparableMiddle n rows = true) {a b : Fin n} (different : a ≠ b)
    (checked : octahedronCheck rows a b = true) {U : Set (WithLowerSet P)}
    (first : WithLowerSet.toLowerSet (diagram.toSource a) ∈ U)
    (second : WithLowerSet.toLowerSet (diagram.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  obtain ⟨i,_,initial⟩ := List.any_eq_true.mp checked
  obtain ⟨lowI, chooseJ⟩ := Bool.and_eq_true_iff.mp initial
  obtain ⟨j,_,next⟩ := List.any_eq_true.mp chooseJ
  obtain ⟨separateMids, upper⟩ := Bool.and_eq_true_iff.mp next
  obtain ⟨lowJ, common⟩ := Bool.and_eq_true_iff.mp upper
  obtain ⟨p,_,firstMin⟩ := List.any_eq_true.mp common
  obtain ⟨belowP, chooseQ⟩ := Bool.and_eq_true_iff.mp firstMin
  obtain ⟨q,_,secondMin⟩ := List.any_eq_true.mp chooseQ
  obtain ⟨separateMinima, belowQ⟩ := Bool.and_eq_true_iff.mp secondMin
  obtain ⟨ia,ib⟩ := Bool.and_eq_true_iff.mp lowI
  obtain ⟨ja,jb⟩ := Bool.and_eq_true_iff.mp lowJ
  obtain ⟨pi,pj⟩ := Bool.and_eq_true_iff.mp belowP
  obtain ⟨qi,qj⟩ := Bool.and_eq_true_iff.mp belowQ
  have pDiff : p ≠ q := (show p < q from of_decide_eq_true separateMinima).ne
  have iDiff : i ≠ j := (show i < j from of_decide_eq_true separateMids).ne
  exact diagram.not_categoricalOpen_octahedron weak (fun {_ _ _ _} l m r => noFourChain_of_checked order short l m r)
    pDiff iDiff different pi pj qi qj ia ib ja jb first second

private theorem shapePair_checked {n : Nat} {rows : Rows}
    {pair : Fin (topLabels n rows).length × Fin (topLabels n rows).length}
    (listed : pair ∈ shapePairs n rows) :
    shapeEdge rows (noComparableMiddle n rows) (topLabel n rows pair.1) (topLabel n rows pair.2) = true := by
  obtain ⟨i,_,others⟩ := List.mem_flatMap.mp listed
  obtain ⟨j,kept,rfl⟩ := List.mem_map.mp others
  exact (List.mem_filter.mp kept).2

/-- A finite coloring check yields a strict lower bound when every selected
pair is forbidden in a single categorical chart. -/
theorem source_gt_of_checked_chart_pair_partition
    {X : Type u} [TopologicalSpace X] {m slots a : Nat} (vertex : Fin m → X)
    {pairs : List (Fin m × Fin m)}
    (checked : chartPartitionCheck slots (pairs.map (fun pair => [pair.1,pair.2])) = true)
    (bad : ∀ pair ∈ pairs, ∀ {U : Set X}, vertex pair.1 ∈ U → vertex pair.2 ∈ U → ¬ IsCategoricalOpen U)
    (before : HasOrdinaryCategory X a) : slots < a := by
  classical
  by_contra! small
  obtain ⟨U, categorical, covers⟩ := before.1
  choose label belongs using fun i => covers (vertex i)
  obtain ⟨group, listGroup, chart, sameColor⟩ := chartPartitionCheck_sound checked
    (fun i => Fin.castLE small (label i))
  obtain ⟨pair, listed, rfl⟩ := List.mem_map.mp listGroup
  have both : label pair.1 = label pair.2 := Fin.ext (congrArg (fun i : Fin slots => i.val)
    ((sameColor pair.1 (by simp)).trans (sameColor pair.2 (by simp)).symm))
  have first := belongs pair.1
  have second : vertex pair.2 ∈ U (label pair.1) := by simpa only [both] using belongs pair.2
  exact bad pair listed first second (categorical _)

/-- The direct rectangle and octahedron checks give a strict lower bound
for the source ordinary category. -/
theorem source_gt_of_lowDimensionalPairPartitionCheck {n slots : Nat} {rows : Rows}
    (checked : lowDimensionalPairPartitionCheck slots n rows = true) (order : StrictOrder n rows)
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    (diagram : WeakDeletionOrderRetract x (CategoryOrder order)) (weak : IsWeakPoint x)
    {a : Nat} (before : HasOrdinaryCategory (WithLowerSet P) a) : slots < a := by
  refine source_gt_of_checked_chart_pair_partition
    (fun i => WithLowerSet.toLowerSet (diagram.toSource (topLabel n rows i))) checked ?_ before
  intro pair listed U occursI occursJ
  obtain ⟨compare, condition⟩ := Bool.and_eq_true_iff.mp (shapePair_checked listed)
  have different : topLabel n rows pair.1 ≠ topLabel n rows pair.2 := (of_decide_eq_true compare).ne
  rcases Bool.or_eq_true_iff.mp condition with rectangles | octa
  · rcases Bool.or_eq_true_iff.mp rectangles with checkedRect | flipped
    · exact rectangleOrientationBlocks order diagram weak different (top_label_isMax order pair.1)
        checkedRect occursI occursJ
    · exact rectangleOrientationBlocks order diagram weak different.symm (top_label_isMax order pair.2)
        flipped occursJ occursI
  · obtain ⟨short,checkedOcta⟩ := Bool.and_eq_true_iff.mp octa
    exact octahedron_blocks order diagram weak short different checkedOcta occursI occursJ

#print axioms source_gt_of_checked_chart_pair_partition
#print axioms source_gt_of_lowDimensionalPairPartitionCheck

end FiniteTopology.HighTarget
