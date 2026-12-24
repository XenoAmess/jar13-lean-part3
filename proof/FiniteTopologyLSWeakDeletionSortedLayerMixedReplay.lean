module

public import FiniteTopologyLSWeakDeletionSortedLayerSlices
public import FiniteTopologyLSWeakDeletionSortedLayerCatalogue
public import FiniteTopologyLSWeakDeletionSortedLayerShared
public import FiniteTopologyLSWeakDeletionSortedLayerRelabel
public import FiniteTopologyLSWeakDeletionSortedLayerUpperMask

@[expose] public section

/-! Direct row checks can replace representative lookup on part of an exhaustive slice. -/
namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure





universe u

def mixedSliceFor {chunks : Nat} [NeZero chunks] (initial : Rows) : Fin chunks :=
  Fin.ofNat chunks (hash initial).toNat

/-- Exhaust one slice of the candidate enumeration. A row that passes the
    direct test needs no representative match. -/
def mixedReplaySlice (k m b : Nat) (direct : Rows → Bool) (representatives : Array Rows)
    {chunks : Nat} [NeZero chunks] (slice : Fin chunks) : Bool :=
  let n := k+m+b
  let bank := buildBank k m representatives
  representatives.all (orderCheck n) && allWithoutDownBeat (k+m) fun initial =>
    if mixedSliceFor initial = slice then
      !initialMinima k initial ||
        let prepared := prepare k m initial
        scanMasks (upperChoices initial) b 0 fun upper =>
          let above := transposeRows (initial ++ upper)
          !(earlierNotMaximal (k+m) above && noPrincipalUpper n above) ||
            (direct above || matchPrepared n bank prepared upper above)
    else true

/-- Complete checked slices give a strict row of the requested abstract order.
    That row either passes the direct test or has a checked representative. -/
theorem covers_of_mixedReplaySlices {k m b chunks : Nat} [NeZero chunks]
    {direct : Rows → Bool} {representatives : Array Rows}
    (checked : ∀ i : Fin chunks, mixedReplaySlice k m b direct representatives i = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x)) :
    ∃ r, ∃ order : StrictOrder (k+m+b) r,
      Nonempty (CategoryOrder order ≃o C) ∧ (direct r = true ∨ r ∈ representatives) := by
  let bank := buildBank k m representatives
  have legal := (Bool.and_eq_true_iff.mp (checked 0)).1
  have split : scanParts k m b (fun initial upper =>
      let above := transposeRows (initial ++ upper)
      !(earlierNotMaximal (k+m) above && noPrincipalUpper (k+m+b) above) ||
        (direct above || matchPrepared (k+m+b) bank (prepare k m initial) upper above)) = true := by
    rw [scanParts, allWithoutDownBeat_eq]
    apply List.all_eq_true.mpr
    intro initial entry
    have block := (Bool.and_eq_true_iff.mp (checked (mixedSliceFor initial))).2
    rw [allWithoutDownBeat_eq] at block
    simpa only [ite_eq_left rfl, if_true] using List.all_eq_true.mp block initial entry
  rw [scanParts_eq] at split
  simp only [List.take_append_drop] at split
  let test := fun below => direct (transposeRows below) || matchPrepared (k+m+b) bank
    (prepare k m (below.take (k+m))) (below.drop (k+m)) (transposeRows below)
  have fast : fastReplay k m b test = true := split
  obtain ⟨below, disposition, encoded, ⟨label⟩⟩ :=
    accepted_of_replay (replay_of_fastReplay fast) core mins mids maxs noIsolated
  rcases Bool.or_eq_true_iff.mp disposition with done | matched
  · exact ⟨_, encoded, ⟨label⟩, Or.inl done⟩
  · obtain ⟨r, member, order, ⟨same⟩⟩ := matchPrepared_sound legal encoded matched
    exact ⟨r, order, ⟨same.trans label⟩, Or.inr member⟩

#print axioms covers_of_mixedReplaySlices

end FiniteTopology.SortedLayerCatalogue
