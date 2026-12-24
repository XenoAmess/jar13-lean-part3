module

public import FiniteTopologyFirstLossListedPrincipals
public import FiniteTopologyLSWeakTwoHighDepthRiseInsertionFold

@[expose] public section

namespace FiniteTopology.FirstLossMasks.Listed
open Topology HighDepthRiseInsertion
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def accepted (r : Rows) (allowed : List (Nat × Nat)) : Bool :=
  (listedWeakDescriptors 12 r).all fun d =>
    foldCheck 12 r d || allowed.contains (d.below, d.above)

theorem retained {P : Type*} [PartialOrder P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x) (nonBeat : ¬ (UpBeat x ∨ DownBeat x))
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (lost : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {r : Rows} (o : StrictOrder 12 r)
    (lab : CategoryOrder o ≃o {z : P // z ≠ x})
    {allowed : List (Nat × Nat)} (bound : accepted r allowed = true) :
    ∃ p : PinnedDownUp o x lab, (p.descriptor.below, p.descriptor.above) ∈ allowed := by
  let p := encodePinnedDownUp o x lab
  have present := mem_listedWeakDescriptors_of_mem (p.mem_nonBeatWeakInsertionDescriptors weak nonBeat)
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp bound p.descriptor present) with folded | here
  · exact (fold_check_contradicts_cover_loss p first lost folded).elim
  · exact ⟨p, List.contains_iff_mem.mp here⟩

#print axioms retained

def label6792 : Rows := [3584, 3584, 3904, 3968, 4032, 4032, 3584, 3584, 3584, 0, 0, 0]
def links6792 : List (Nat × Nat) := [(0, 4044)]

theorem reduced6792 : accepted label6792 links6792 = true := by decide +kernel
#print axioms reduced6792

end FiniteTopology.FirstLossMasks.Listed