module

public import FiniteTopologyR865RestrictedBeatAttachmentChecks

@[expose] public section

namespace FiniteTopology.WeakDeletionMaskedBeat

def supportedClosureVertices {n : Nat} (side : Vector Nat n) (allowed : Nat) :
    List (Fin n) :=
  (List.finRange n).filter (fun i => allowed.testBit i && side.get i != 0)

def closedOnVertices {n : Nat} (side : Vector Nat n) (vertices : List (Fin n))
    (part : Nat) : Bool :=
  vertices.all (fun i => !part.testBit i || faceSubset (side.get i) part)

private theorem closedOnSupportedVertices_eq {n : Nat} (side : Vector Nat n) {allowed part : Nat}
    (subset : faceSubset part allowed = true) :
    closedOnVertices side (supportedClosureVertices side allowed) part = closedForMasks side part := by
  apply Bool.eq_iff_iff.mpr
  simp only [closedOnVertices, supportedClosureVertices, closedForMasks,
    List.all_eq_true, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]
  constructor
  · intro projected i _
    by_cases active : part.testBit i = true
    · by_cases required : side.get i = 0
      · simp [required,faceSubset]
      · exact projected i ⟨faceSubset_iff.mp subset i active, by simp [required]⟩
    · have off : part.testBit i = false := Bool.eq_false_iff.mpr active
      simp only [off,Bool.not_false,Bool.true_or]
  · intro accepted i _
    exact accepted i trivial

def supportedClosedBeatSubsets {n : Nat} (side : Vector Nat n) (allowed : Nat) :
    List Nat :=
  let vertices := supportedClosureVertices side allowed
  let subsets := extensionSubmasks allowed n
  if vertices.isEmpty then subsets else subsets.filter (closedOnVertices side vertices)

theorem supportedClosedBeatSubsets_eq {n : Nat} (side : Vector Nat n) (allowed : Nat) :
    supportedClosedBeatSubsets side allowed =
      (extensionSubmasks allowed n).filter (closedForMasks side) := by
  have matching :
      (extensionSubmasks allowed n).filter (closedOnVertices side (supportedClosureVertices side allowed)) =
        (extensionSubmasks allowed n).filter (closedForMasks side) := by
    apply List.filter_congr
    intro part included
    exact closedOnSupportedVertices_eq side (mem_extensionSubmasks_iff.mp included).2
  rw [← matching]
  cases support : supportedClosureVertices side allowed with
  | nil =>
      unfold supportedClosedBeatSubsets
      rw [support]
      change extensionSubmasks allowed n = (extensionSubmasks allowed n).filter (fun _ => true)
      simp
  | cons first remaining =>
      simp [supportedClosedBeatSubsets,support]

def supportedAttachmentChunk {n : Nat} (upper lower : Vector Nat n) (w : Fin n) :
    List (Fin n × DownUpDescriptor) :=
  ((supportedClosedBeatSubsets upper (upper.get w)).map
    (fun hi => (w, ⟨lower.get w ||| 2^w.val,hi⟩))) ++
  ((supportedClosedBeatSubsets lower (lower.get w)).map
    (fun lo => (w, ⟨lo,upper.get w ||| 2^w.val⟩)))

def supportedRestrictedBeatAttachments (n : Nat) (r : Rows) (keep : Fin n → Bool) :
    List (Fin n × DownUpDescriptor) :=
  let upper := upperMasks n r
  let lower := lowerMasks n r
  ((List.finRange n).filter keep).flatMap (supportedAttachmentChunk upper lower)

theorem supportedRestrictedBeatAttachments_eq (n : Nat) (r : Rows) (keep : Fin n → Bool) :
    supportedRestrictedBeatAttachments n r keep = restrictedCachedBeatAttachments n r keep := by
  have same : supportedAttachmentChunk (upperMasks n r) (lowerMasks n r) =
      attachmentChunk (upperMasks n r) (lowerMasks n r) := by
    funext w
    simp only [supportedAttachmentChunk,supportedClosedBeatSubsets_eq,attachmentChunk]
  simp only [supportedRestrictedBeatAttachments,restrictedCachedBeatAttachments,same]

#print axioms supportedClosedBeatSubsets_eq
#print axioms supportedRestrictedBeatAttachments_eq

end FiniteTopology.WeakDeletionMaskedBeat
