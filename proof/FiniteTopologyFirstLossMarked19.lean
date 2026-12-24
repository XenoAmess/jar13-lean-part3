module

public import FiniteTopologyFirstLossJoint447
public import FiniteTopologyFirstLossListedScreen
public import FiniteTopologyFirstLossScreen4661
public import FiniteTopologyFirstLossScreen6939
public import FiniteTopologyFirstLossScreen8410
public import FiniteTopologyFirstLossScreen8414
public import FiniteTopologyFirstLossScreen8915
public import FiniteTopologyFirstLossScreen92591
public import FiniteTopologyFirstLossScreen105960
public import FiniteTopologyFirstLossScreen106301
public import FiniteTopologyFirstLossScreen214496
public import FiniteTopologyFirstLossScreen214504
public import FiniteTopologyFirstLossScreen216793
public import FiniteTopologyFirstLossScreen216801
public import FiniteTopologyFirstLossScreen231421
public import FiniteTopologyFirstLossScreen231424
public import FiniteTopologyFirstLossScreen231425
public import FiniteTopologyFirstLossScreen302669
public import FiniteTopologyFirstLossScreen309000
public import FiniteTopologyFirstLossScreen315799

@[expose] public section

namespace FiniteTopology.FirstLossUnmarked
open Topology FirstLossMasks.Listed FirstLossCycleInterface
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

structure Entry where
  rows : Rows
  marks : List (Nat × Nat)

def entries : List Entry := [
  ⟨label4661, links4661⟩,
  ⟨label6792, links6792⟩,
  ⟨label6939, links6939⟩,
  ⟨label8410, links8410⟩,
  ⟨label8414, links8414⟩,
  ⟨label8915, links8915⟩,
  ⟨label92591, links92591⟩,
  ⟨label105960, links105960⟩,
  ⟨label106301, links106301⟩,
  ⟨label214496, links214496⟩,
  ⟨label214504, links214504⟩,
  ⟨label216793, links216793⟩,
  ⟨label216801, links216801⟩,
  ⟨label231421, links231421⟩,
  ⟨label231424, links231424⟩,
  ⟨label231425, links231425⟩,
  ⟨label302669, links302669⟩,
  ⟨label309000, links309000⟩,
  ⟨label315799, links315799⟩
]

theorem screened : entries.all (fun e => accepted e.rows e.marks) = true := by
  simp only [entries, List.all_cons, List.all_nil, Bool.and_self,
    reduced4661, reduced6792, reduced6939, reduced8410, reduced8414, reduced8915, reduced92591, reduced105960, reduced106301, reduced214496, reduced214504, reduced216793, reduced216801, reduced231421, reduced231424, reduced231425, reduced302669, reduced309000, reduced315799]

def registered (q : Rows) (mark : Nat × Nat) : Bool :=
  let r := appendDownUp 12 q ⟨mark.1,mark.2⟩
  FirstLossTable.sources.contains r || FirstLossTable.sources.contains (dualRows 13 r)

theorem matched : entries.all (fun e => e.marks.all (registered e.rows)) = true := by
  decide +kernel

theorem no_link {P : Type*} [PartialOrder P] [Finite P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x) (nonBeat : ¬ (UpBeat x ∨ DownBeat x))
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (lost : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {r : Rows} (listed : r ∈ entries.map Entry.rows) (o : StrictOrder 12 r)
    (lab : CategoryOrder o ≃o {z : P // z ≠ x}) : False := by
  obtain ⟨e, here, rfl⟩ := List.mem_map.mp listed
  obtain ⟨p, mem⟩ := retained weak nonBeat first lost o lab (List.all_eq_true.mp screened e here)
  have known := List.all_eq_true.mp (List.all_eq_true.mp matched e here)
    (p.descriptor.below, p.descriptor.above) mem
  rcases Bool.or_eq_true_iff.mp known with direct | reverse
  · exact FirstLossTable.noFirst (List.contains_iff_mem.mp direct) p.order p.iso first
  · have flip : CategoryOrder p.order.dualRows ≃o Pᵒᵈ :=
      (show CategoryOrder p.order.dualRows ≃o (CategoryOrder p.order)ᵒᵈ from p.order.dualRowsOrderIso).trans
        p.iso.dual
    exact FirstLossTable.noFirst (List.contains_iff_mem.mp reverse) p.order.dualRows flip
      (firstCover_dual first)

theorem either_link {P : Type*} [PartialOrder P] [Finite P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x) (nonBeat : ¬ (UpBeat x ∨ DownBeat x))
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (lost : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {r : Rows} (listed : r ∈ entries.map Entry.rows) (o : StrictOrder 12 r)
    (alt : FirstLossTable.EitherOrder (CategoryOrder o) {z : P // z ≠ x}) : False := by
  rcases alt with direct | reverse
  · exact no_link weak nonBeat first lost listed o (Classical.choice direct)
  let x' := OrderDual.toDual x
  let Q := {z : Pᵒᵈ // z ≠ x'}
  let lab : CategoryOrder o ≃o Q := (Classical.choice reverse).dual
  have noBeat' : ¬ (UpBeat x' ∨ DownBeat x') := fun bad =>
    nonBeat (bad.elim Or.inr Or.inl)
  have absent : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision Q 1)) 2 :=
    fun h => lost (firstCover_dual (P := Q) h)
  exact no_link (weakPoint_dual weak) noBeat' (firstCover_dual first) absent listed o lab

#print axioms screened
#print axioms matched
#print axioms no_link
#print axioms either_link

end FiniteTopology.FirstLossUnmarked