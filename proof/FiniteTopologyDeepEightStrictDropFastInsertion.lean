module

public import FiniteTopologyDeepEightStrictDropCandidateRoutes
public import FiniteTopologyDeepEightStrictDropOldDominator
public import FiniteTopologyDeepEightFastInsertionAudit

@[expose] public section

namespace FiniteTopology.DeepEightStrictDrop

open MarkedOrder DeepEightCatalogue DeepEightScreen WeakDeletionMaskedBeat

structure FastStrictInsertionWitnesses where
  original : LastInsertionWitnesses
  old : List OldDominator
  isolateUpper : List (Fin 13 × Fin 13)
  isolateLower : List (Fin 13 × Fin 13)

theorem checked_neighborhood_eq {base : Rows} {d : DownUpDescriptor} (live : Nat)
    (order : StrictOrder 13 (appendDownUp 12 base d)) (isolates : List (Fin 13 × Fin 13)) :
    checkedNeighborhood base d live isolates =
      maskedGreedy (upperMasks 13 (appendDownUp 12 base d)) (lowerMasks 13 (appendDownUp 12 base d)) 13 live := by
  unfold checkedNeighborhood
  split
  next yes =>
    obtain ⟨⟨p, q⟩, _, certified⟩ := List.any_eq_true.mp yes
    exact (isolated_pair_blocks_masked_contraction order live p q certified).symm
  next =>
    have upper : Vector.ofFn (appendedUpperMask 12 base d) = upperMasks 13 (appendDownUp 12 base d) :=
      congrArg (fun f : Fin 13 → Nat => Vector.ofFn f) (funext (appendedUpperMask_eq base d))
    have lower : Vector.ofFn (appendedLowerMask 12 base d) = lowerMasks 13 (appendDownUp 12 base d) :=
      congrArg (fun f : Fin 13 → Nat => Vector.ofFn f) (funext (appendedLowerMask_eq base d))
    rw [upper, lower]

def FastStrictInsertionWitnesses.appendedMaskedWeak (w : FastStrictInsertionWitnesses)
    (d : DownUpDescriptor) : Bool :=
  checkedNeighborhood w.original.rows d (appendedUpperMask 12 w.original.rows d 11) w.isolateUpper ||
    checkedNeighborhood w.original.rows d (appendedLowerMask 12 w.original.rows d 11) w.isolateLower

theorem appendedMaskedWeak_eq (w : FastStrictInsertionWitnesses) (d : DownUpDescriptor)
    (order : StrictOrder 13 (appendDownUp 12 w.original.rows d)) :
    w.appendedMaskedWeak d =
      maskedWeak (upperMasks 13 (appendDownUp 12 w.original.rows d))
        (lowerMasks 13 (appendDownUp 12 w.original.rows d)) 11 := by
  unfold FastStrictInsertionWitnesses.appendedMaskedWeak
  rw [checked_neighborhood_eq _ order, checked_neighborhood_eq _ order,
    appendedUpperMask_eq, appendedLowerMask_eq]
  rfl

def FastStrictInsertionWitnesses.checkDatum (w : FastStrictInsertionWitnesses)
    (representatives : Array Rows) (d : DownUpDescriptor) : Bool :=
  let old := w.old.filter (fun claim => claim.holds w.original.rows 11)
  old.any (fun claim => claim.survives d) || !(w.appendedMaskedWeak d) ||
    checkCandidateRoute representatives (appendDownUp 12 w.original.rows d) 11
      ((w.original.routes.find? (fun entry => d.below == entry.1.below && d.above == entry.1.above)).map Prod.snd)

def FastStrictInsertionWitnesses.check (w : FastStrictInsertionWitnesses) (representatives : Array Rows) : Bool :=
  (beatInsertionDescriptorsAt 12 w.original.rows 11).all (w.checkDatum representatives)

theorem FastStrictInsertionWitnesses.sound (slot : Fin 3) {j : Nat}
    {representatives : Array Rows} {w : FastStrictInsertionWitnesses}
    (checked : w.check representatives = true) {d : DownUpDescriptor}
    (present : d ∈ beatInsertionDescriptorsAt 12 w.original.rows 11)
    (order : StrictOrder 13 (appendDownUp 12 w.original.rows d))
    (actual : HasAtlasProfile (ofRows order 11) 8 2 (slot.val + 5) j) :
    ∃ (i : Nat) (target : Rows), representatives[i]? = some target ∧
      ∃ targetOrder : StrictOrder 13 target, ∃ labels : CategoryOrder order ≃o CategoryOrder targetOrder,
        labels (11 : Fin 13) = (12 : Fin 13) := by
  have step := List.all_eq_true.mp checked d present
  rcases Bool.or_eq_true_iff.mp step with earlier | route
  · rcases Bool.or_eq_true_iff.mp earlier with old | weak
    · obtain ⟨claim, listed, survives⟩ := List.any_eq_true.mp old
      have held := (List.mem_filter.mp listed).2
      exact (claim.rejects_strict_drop slot held survives order actual).elim
    · have gated := strictDropCandidate_necessary slot order 11 actual
      have contraction := strictDropCandidate_weak gated
      simp [appendedMaskedWeak_eq w d order, contraction] at weak
  · exact checkedCandidateRoute_sound route order (strictDropCandidate_necessary slot order 11 actual)

#print axioms appendedMaskedWeak_eq
#print axioms FastStrictInsertionWitnesses.sound

end FiniteTopology.DeepEightStrictDrop

