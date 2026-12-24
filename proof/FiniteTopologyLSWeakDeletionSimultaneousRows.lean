module

public import FiniteTopologyLSWeakDeletionSimultaneousParameters

@[expose] public section
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

namespace FiniteTopology.WeakDeletionSimultaneous

variable {P : Type*} [PartialOrder P]

/-- Expand the unmodified core by the two named parameters. -/
def simultaneousRows {n : Nat} (r : Rows) (x : Fin n) (p q : AttachmentParameters) : Rows :=
  appendDownUp (n+1) (appendDownUp n r (p.descriptor n r x)) (p.descriptorAfter q n r x)

private theorem AttachmentParameters.descriptorBound {n : Nat} {r : Rows} {x : Fin n}
    {p : AttachmentParameters} (valid : p.Admissible n r x) :
    (p.descriptor n r x).below < 2^n ∧ (p.descriptor n r x).above < 2^n := by
  cases h : p.above
  · simp only [AttachmentParameters.Admissible, h, Bool.false_eq_true, if_false] at valid
    have bound := (mem_extensionSubmasks_iff.mp (List.mem_filter.mp valid).1).1
    simpa [AttachmentParameters.descriptor, h] using And.intro bound (principalUpper_bound r x)
  · simp only [AttachmentParameters.Admissible, h, if_true] at valid
    have bound := (mem_extensionSubmasks_iff.mp (List.mem_filter.mp valid).1).1
    simpa [AttachmentParameters.descriptor, h] using And.intro (principalLower_bound r x) bound

private theorem added_bit_old {n m : Nat} (new : Bool) (i : Fin n) :
    (m ||| (if new then 2^n else 0)).testBit i.castSucc = m.testBit i := by
  cases new <;> simp [Nat.testBit_or, Nat.testBit_two_pow, i.isLt.ne.symm]

private theorem added_bit_last {n m : Nat} (bounded : m < 2^n) (new : Bool) :
    (m ||| (if new then 2^n else 0)).testBit n = new := by
  cases new <;> simp [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_lt_two_pow bounded]

private theorem lower_bits_after_old {n : Nat} (p q : AttachmentParameters) (r : Rows)
    (x i : Fin n) : (p.descriptorAfter q n r x).below.testBit i.castSucc =
      (q.descriptor n r x).below.testBit i := added_bit_old _ i

private theorem upper_bits_after_old {n : Nat} (p q : AttachmentParameters) (r : Rows)
    (x i : Fin n) : (p.descriptorAfter q n r x).above.testBit i.castSucc =
      (q.descriptor n r x).above.testBit i := added_bit_old _ i

private theorem lower_bits_after_last {n : Nat} (p q : AttachmentParameters) (r : Rows)
    (x : Fin n) (valid : q.Admissible n r x) :
    (p.descriptorAfter q n r x).below.testBit (Fin.last n) = (!p.above && q.above) :=
  added_bit_last (q.descriptorBound valid).1 _

private theorem upper_bits_after_last {n : Nat} (p q : AttachmentParameters) (r : Rows)
    (x : Fin n) (valid : q.Admissible n r x) :
    (p.descriptorAfter q n r x).above.testBit (Fin.last n) = (p.above && !q.above) :=
  added_bit_last (q.descriptorBound valid).2 _

private def pairedLabels {n : Nat} (f : Fin n → P) (y z : P) : Fin (n+2) → P :=
  Fin.lastCases z (Fin.lastCases y f)

private theorem simultaneousRows_spec {n : Nat} {r : Rows} (f : Fin n → P)
    (coreRows : ∀ i j : Fin n, strict r i j = true ↔ f i < f j)
    (x : Fin n) {y z : P} {p q : AttachmentParameters}
    (yp : ReadsAttachment (r := r) f x y p) (zq : ReadsAttachment (r := r) f x z q)
    (hy : BeatDominatedBy y (f x)) (hz : BeatDominatedBy z (f x)) :
    ∀ i j : Fin (n+2), strict (simultaneousRows r x p q) i j = true ↔
      pairedLabels f y z i < pairedLabels f y z j := by
  intro i j
  unfold simultaneousRows
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      rw [appendDownUp_last_last]
      simp [pairedLabels]
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        rw [appendDownUp_last_old, upper_bits_after_last p q r x zq.admissible,
          Bool.and_eq_true, Bool.not_eq_true', yp.above, zq.below]
        simpa [pairedLabels, and_comm] using (lt_iff_through_common_dominator hz hy).symm
      | cast j =>
        rw [appendDownUp_last_old, upper_bits_after_old]
        simpa [pairedLabels] using zq.upperBits j
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        rw [appendDownUp_old_last, lower_bits_after_last p q r x zq.admissible,
          Bool.and_eq_true, Bool.not_eq_true', yp.below, zq.above]
        simpa [pairedLabels] using (lt_iff_through_common_dominator hy hz).symm
      | cast j =>
        rw [appendDownUp_old_old]
        induction j using Fin.lastCases with
        | last =>
          rw [appendDownUp_last_last]
          simp [pairedLabels]
        | cast j =>
          rw [appendDownUp_last_old]
          simpa [pairedLabels] using yp.upperBits j
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [appendDownUp_old_last, lower_bits_after_old]
        simpa [pairedLabels] using zq.lowerBits i
      | cast j =>
        rw [appendDownUp_old_old]
        induction j using Fin.lastCases with
        | last =>
          rw [appendDownUp_old_last]
          simpa [pairedLabels] using yp.lowerBits i
        | cast j =>
          rw [appendDownUp_old_old]
          simpa [pairedLabels] using coreRows i j

omit [PartialOrder P] in
private theorem lastCases_injective {n : Nat} {f : Fin n → P} {y : P}
    (injective : Function.Injective f) (old : ∀ i : Fin n, f i ≠ y) :
    Function.Injective (Fin.lastCases y f) := by
  intro i j same
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j => exact ((old j) (by simpa using same.symm)).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact ((old i) (by simpa using same)).elim
    | cast j => exact congrArg Fin.castSucc (injective (by simpa using same))

omit [PartialOrder P] in
private theorem pairedLabels_bijective {n : Nat} {f : Fin n → P} {y z : P}
    (injective : Function.Injective f) (old : ∀ i : Fin n, f i ≠ y ∧ f i ≠ z) (different : y ≠ z)
    (complete : ∀ v, v ≠ y → v ≠ z → ∃ i : Fin n, f i = v) :
    Function.Bijective (pairedLabels f y z) := by
  constructor
  · apply lastCases_injective (lastCases_injective injective fun i => (old i).1)
    intro i
    induction i using Fin.lastCases with
    | last => simpa using different
    | cast i => simpa using (old i).2
  · intro v
    by_cases first : v = y
    · exact ⟨(Fin.last n).castSucc, by simp [pairedLabels,first]⟩
    by_cases second : v = z
    · exact ⟨Fin.last (n+1), by simp [pairedLabels,second]⟩
    obtain ⟨i, value⟩ := complete v first second
    exact ⟨i.castSucc.castSucc, by simpa [pairedLabels] using value⟩

private theorem exists_simultaneousOrderIso {n : Nat} {r : Rows} (f : Fin n → P)
    (coreRows : ∀ i j : Fin n, strict r i j = true ↔ f i < f j)
    (injective : Function.Injective f) {y z : P}
    (old : ∀ i : Fin n, f i ≠ y ∧ f i ≠ z) (different : y ≠ z)
    (complete : ∀ v, v ≠ y → v ≠ z → ∃ i : Fin n, f i = v)
    (x : Fin n) {p q : AttachmentParameters}
    (yp : ReadsAttachment (r := r) f x y p) (zq : ReadsAttachment (r := r) f x z q)
    (hy : BeatDominatedBy y (f x)) (hz : BeatDominatedBy z (f x)) :
    ∃ full : StrictOrder (n+2) (simultaneousRows r x p q), ∃ iso : CategoryOrder full ≃o P,
      (∀ i : Fin n, iso i.castSucc.castSucc = f i) ∧
      iso (Fin.last n).castSucc = y ∧ iso (Fin.last (n+1)) = z := by
  have comparison := simultaneousRows_spec f coreRows x yp zq hy hz
  let full : StrictOrder (n+2) (simultaneousRows r x p q) :=
    ⟨fun i => Bool.eq_false_iff.mpr fun h => (lt_irrefl _) ((comparison i i).mp h),
     fun i j k ij jk => (comparison i k).mpr (((comparison i j).mp ij).trans ((comparison j k).mp jk))⟩
  have bijective := pairedLabels_bijective injective old different complete
  let equivalence := Equiv.ofBijective (pairedLabels f y z) bijective
  let iso : CategoryOrder full ≃o P :=
    ⟨equivalence, fun {i j} => by
      let i' : Fin (n+2) := i
      let j' : Fin (n+2) := j
      change pairedLabels f y z i' ≤ pairedLabels f y z j' ↔
        i' = j' ∨ strict (simultaneousRows r x p q) i' j' = true
      rw [le_iff_eq_or_lt, bijective.1.eq_iff, comparison]⟩
  refine ⟨full, iso, fun i => ?_, ?_, ?_⟩
  · change pairedLabels f y z i.castSucc.castSucc = f i
    simp [pairedLabels]
  · change pairedLabels f y z (Fin.last n).castSucc = y
    simp [pairedLabels]
  · change pairedLabels f y z (Fin.last (n+1)) = z
    simp [pairedLabels]

/-- Two beat points with a common surviving dominator have an encoding in the
ordered finite enumeration, preserving every old label. -/
theorem exists_ordered_simultaneousRows {n : Nat} {r : Rows} (f : Fin n → P)
    (coreRows : ∀ i j : Fin n, strict r i j = true ↔ f i < f j)
    (injective : Function.Injective f) {y z : P}
    (old : ∀ i : Fin n, f i ≠ y ∧ f i ≠ z) (different : y ≠ z)
    (complete : ∀ v, v ≠ y → v ≠ z → ∃ i : Fin n, f i = v)
    (x : Fin n) (hy : BeatDominatedBy y (f x)) (hz : BeatDominatedBy z (f x)) :
    ∃ p q : AttachmentParameters, orderedParameters p q ∧ p.Admissible n r x ∧ q.Admissible n r x ∧
      ∃ full : StrictOrder (n+2) (simultaneousRows r x p q), ∃ iso : CategoryOrder full ≃o P,
        (∀ i : Fin n, iso i.castSucc.castSucc = f i) ∧
        ((iso (Fin.last n).castSucc = y ∧ iso (Fin.last (n+1)) = z) ∨
          (iso (Fin.last n).castSucc = z ∧ iso (Fin.last (n+1)) = y)) := by
  obtain ⟨p, yp⟩ := exists_attachmentParameters f injective coreRows x y hy
  obtain ⟨q, zq⟩ := exists_attachmentParameters f injective coreRows x z hz
  rcases orderedParameters_total p q with ordered | swapped
  · obtain ⟨full, iso, fixed, labels⟩ := exists_simultaneousOrderIso f coreRows injective old different complete x yp zq hy hz
    exact ⟨p,q,ordered,yp.admissible,zq.admissible,full,iso,fixed,Or.inl labels⟩
  · obtain ⟨full, iso, fixed, labels⟩ := exists_simultaneousOrderIso f coreRows injective
      (fun i => (old i).symm) different.symm (fun v vz vy => complete v vy vz) x zq yp hz hy
    exact ⟨q,p,swapped,zq.admissible,yp.admissible,full,iso,fixed,Or.inr labels⟩

#print axioms exists_ordered_simultaneousRows

end FiniteTopology.WeakDeletionSimultaneous
