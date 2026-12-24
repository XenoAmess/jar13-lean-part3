module

public import FiniteTopologyR865ExceptionalTenPaddedMarkCheck

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkCheck

open Topology HighDepthRiseInsertion
universe u

/-- In a rigid first-cover loss, the marked-cut screen returns a source
model once the checked fold and old-dominator possibilities are ruled out. -/
theorem markedCutCheck_source_model
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x) (nonBeat : ¬ (UpBeat x ∨ DownBeat x))
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {n : Nat} {row : Rows} (order : StrictOrder n row)
    (labels : CategoryOrder order ≃o {z : P // z ≠ x})
    {keys : List (Nat × Rows)}
    (markedChecked : markedCutCheck n keys row = true) :
    ∃ raw, (n+1,raw) ∈ keys ∧ ∃ source : StrictOrder (n+1) raw,
      ∃ names : CategoryOrder source ≃o P, names (Fin.last n) = x := by
  let pin := encodePinnedDownUp order x labels
  have present := mem_precomputedWeakNonBeatDescriptors_of_mem
    (pin.mem_nonBeatWeakInsertionDescriptors weak nonBeat)
  have verdict := List.all_eq_true.mp markedChecked pin.descriptor present
  rcases Bool.or_eq_true_iff.mp verdict with earlier | recorded
  · rcases Bool.or_eq_true_iff.mp earlier with fold | old
    · exact (fold_check_contradicts_cover_loss pin first missing fold).elim
    · exact Bool.noConfusion ((old_dominator_false pin rigid).symm.trans old)
  · have matching := List.contains_iff_mem.mp recorded
    exact ⟨_,matching,pin.order,pin.iso,pin.last⟩

#print axioms markedCutCheck_source_model
end FiniteTopology.ThirteenExceptionalTenCoreMarkCheck
