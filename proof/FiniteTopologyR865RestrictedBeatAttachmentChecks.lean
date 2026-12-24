module

public import FiniteTopologyR865OriginalCachedBeatAttachments

@[expose] public section

namespace FiniteTopology.WeakDeletionMaskedBeat

def attachmentChunk {n : Nat} (upper lower : Vector Nat n)
    (w : Fin n) : List (Fin n × DownUpDescriptor) :=
  (((extensionSubmasks (upper.get w) n).filter (closedForMasks upper)).map
    (fun hi => (w, ⟨lower.get w ||| 2^w.val, hi⟩))) ++
  (((extensionSubmasks (lower.get w) n).filter (closedForMasks lower)).map
    (fun lo => (w, ⟨lo, upper.get w ||| 2^w.val⟩)))

/-- Preselect the dominators before producing their beat extensions. -/
def restrictedCachedBeatAttachments (n : Nat) (r : Rows) (keep : Fin n → Bool) :
    List (Fin n × DownUpDescriptor) :=
  ((List.finRange n).filter keep).flatMap (attachmentChunk (upperMasks n r) (lowerMasks n r))

private theorem attachmentChunk_filter {n : Nat} (upper lower : Vector Nat n)
    (w : Fin n) (keep : Fin n → Bool) :
    (attachmentChunk upper lower w).filter (fun entry => keep entry.1) =
      if keep w then attachmentChunk upper lower w else [] := by
  cases h : keep w <;>
    simp [attachmentChunk, List.filter_append, List.filter_map, Function.comp_def, h]

private theorem flatMap_after_filter {A B : Type} (roster : List A)
    (keep : A → Bool) (f : A → List B) :
    (roster.filter keep).flatMap f = roster.flatMap (fun w => if keep w then f w else []) := by
  induction roster with
  | nil => rfl
  | cons w rest valid =>
      cases h : keep w <;> simp [h,valid]

theorem restrictedCachedBeatAttachments_eq (n : Nat) (r : Rows) (keep : Fin n → Bool) :
    restrictedCachedBeatAttachments n r keep =
      (cachedBeatAttachments n r).filter (fun entry => keep entry.1) := by
  have base : cachedBeatAttachments n r =
      (List.finRange n).flatMap (attachmentChunk (upperMasks n r) (lowerMasks n r)) := rfl
  simp only [restrictedCachedBeatAttachments,base, List.filter_flatMap,attachmentChunk_filter]
  exact flatMap_after_filter (List.finRange n) keep (attachmentChunk (upperMasks n r) (lowerMasks n r))

theorem all_restricted_cached_attachments (n : Nat) (r : Rows)
    (keep : Fin n → Bool) (check : Fin n × DownUpDescriptor → Bool) :
    (restrictedCachedBeatAttachments n r keep).all check =
      (cachedBeatAttachments n r).all (fun entry => !keep entry.1 || check entry) := by
  rw [restrictedCachedBeatAttachments_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_filter,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro selected entry member
    cases good : keep entry.1
    · exact Or.inl rfl
    · exact Or.inr (selected entry ⟨member,good⟩)
  · rintro all entry ⟨member,good⟩
    exact (all entry member).resolve_left (fun rejected => Bool.noConfusion (good.symm.trans rejected))

#print axioms restrictedCachedBeatAttachments_eq
#print axioms all_restricted_cached_attachments

end FiniteTopology.WeakDeletionMaskedBeat
