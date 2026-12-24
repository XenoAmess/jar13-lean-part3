module

public import FiniteTopologyR139TwoBeatOriginalDoubleBeatEncoding
import all FiniteTopologyBeatDescriptorEnumeration
import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

/-! A common specified beat dominator determines all comparisons between the
two attached points, and the allowable opposite masks on the surviving order. -/
namespace FiniteTopology.WeakDeletionSimultaneous

open private eq_mask_of_bits from FiniteTopologyBeatDescriptorEnumeration

variable {P : Type*} [PartialOrder P]

/-- Strict comparison between two points attached to the same surviving point
is precisely strict comparison through that point. -/
theorem lt_iff_through_common_dominator {x y z : P}
    (hy : BeatDominatedBy y x) (hz : BeatDominatedBy z x) :
    y < z ↔ y < x ∧ x < z := by
  have different {v : P} (h : BeatDominatedBy v x) : x ≠ v := by
    rcases h with upper | lower
    · exact upper.1.ne.symm
    · exact lower.1.ne
  exact ⟨fun lt => ⟨hz.gt_of_gt_of_ne lt (different hy), hy.lt_of_lt_of_ne lt (different hz)⟩,
    fun h => h.1.trans h.2⟩

structure AttachmentParameters where
  above : Bool
  opposite : Nat

/-- The optional side is closed and lies in the strict opposite neighborhood
of the specified surviving label. -/
def AttachmentParameters.Admissible (p : AttachmentParameters) (n : Nat) (r : Rows) (x : Fin n) : Prop :=
  if p.above then
    p.opposite ∈ (extensionSubmasks (extensionAbove n r x) n).filter (upperMaskCheck n r)
  else
    p.opposite ∈ (extensionSubmasks (extensionBelow n r x) n).filter (lowerMaskCheck n r)

/-- The specified beat witness forces the principal side of the inserted point. -/
def AttachmentParameters.descriptor (p : AttachmentParameters) (n : Nat) (r : Rows)
    (x : Fin n) : DownUpDescriptor :=
  if p.above then ⟨extensionPrincipalLower n r x, p.opposite⟩
  else ⟨p.opposite, extensionPrincipalUpper n r x⟩

/-- The scan appends a below attachment before an above attachment. Within
one side it lists opposite masks in descending numeric order. -/
def orderedParameters (p q : AttachmentParameters) : Prop :=
  (p.above = false ∧ q.above = true) ∨
    (p.above = q.above ∧ q.opposite ≤ p.opposite)

theorem orderedParameters_total (p q : AttachmentParameters) :
    orderedParameters p q ∨ orderedParameters q p := by
  unfold orderedParameters
  cases hp : p.above <;> cases hq : q.above <;>
    simp only [hp,hq, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and,
      false_or, true_or, or_true]
  all_goals try exact le_total q.opposite p.opposite

/-- Both attachments are reconstructed from the same original core. The only
new inter-attachment edge goes from the below point to the above point. -/
def AttachmentParameters.descriptorAfter (p q : AttachmentParameters) (n : Nat) (r : Rows)
    (x : Fin n) : DownUpDescriptor :=
  let d := q.descriptor n r x
  ⟨d.below ||| (if !p.above && q.above then 2^n else 0),
    d.above ||| (if p.above && !q.above then 2^n else 0)⟩

structure ReadsAttachment {n : Nat} {r : Rows} (f : Fin n → P)
    (x : Fin n) (y : P) (p : AttachmentParameters) : Prop where
  above : p.above = true ↔ f x < y
  below : p.above = false ↔ y < f x
  lowerBits : ∀ i : Fin n, (p.descriptor n r x).below.testBit i = true ↔ f i < y
  upperBits : ∀ i : Fin n, (p.descriptor n r x).above.testBit i = true ↔ y < f i
  admissible : p.Admissible n r x

/-- Extract the opposite mask from the actual induced core; the readback and
closure statements transfer directly to the finite descriptor enumerator. -/
theorem exists_attachmentParameters {n : Nat} {r : Rows} (f : Fin n → P)
    (injective : Function.Injective f)
    (order : ∀ i j : Fin n, strict r i j = true ↔ f i < f j)
    (x : Fin n) (y : P) (beat : BeatDominatedBy y (f x)) :
    ∃ p : AttachmentParameters, ReadsAttachment (r := r) f x y p := by
  classical
  rcases beat with ⟨below, least⟩ | ⟨above, greatest⟩
  · let lows := extensionMask (fun i => if h : i < n then decide (f ⟨i,h⟩ < y) else false) n
    let p : AttachmentParameters := ⟨false, lows⟩
    have lowsBit (i : Fin n) : lows.testBit i = true ↔ f i < y := by
      simp [lows, testBit_extensionMask, i.isLt]
    refine ⟨p, ⟨?_, ?_, lowsBit, ?_, ?_⟩⟩
    · exact ⟨fun h => Bool.noConfusion h, fun h => (lt_asymm below h).elim⟩
    · exact ⟨fun _ => below, fun _ => rfl⟩
    · intro i
      change (extensionPrincipalUpper n r x).testBit i = true ↔ y < f i
      rw [testBit_principalUpper, order, ← injective.eq_iff, ← le_iff_eq_or_lt]
      exact ⟨below.trans_le, least _⟩
    · change lows ∈ (extensionSubmasks (extensionBelow n r x) n).filter (lowerMaskCheck n r)
      have bounded : lows < 2^n := extensionMask_bound _ _
      refine List.mem_filter.mpr ⟨mem_extensionSubmasks_iff.mpr ⟨bounded, ?_⟩, lowerMaskCheck_iff.mpr ?_⟩
      · apply subset_mask_of_bits bounded
        intro i lo
        rw [testBit_extensionBelow]
        exact (order i x).mpr (((lowsBit i).mp lo).trans below)
      · intro i j ij lo
        exact (lowsBit i).mpr (((order i j).mp ij).trans ((lowsBit j).mp lo))
  · let highs := extensionMask (fun i => if h : i < n then decide (y < f ⟨i,h⟩) else false) n
    let p : AttachmentParameters := ⟨true, highs⟩
    have highsBit (i : Fin n) : highs.testBit i = true ↔ y < f i := by
      simp [highs, testBit_extensionMask, i.isLt]
    refine ⟨p, ⟨?_, ?_, ?_, highsBit, ?_⟩⟩
    · exact ⟨fun _ => above, fun _ => rfl⟩
    · exact ⟨fun h => Bool.noConfusion h, fun h => (lt_asymm above h).elim⟩
    · intro i
      change (extensionPrincipalLower n r x).testBit i = true ↔ f i < y
      rw [testBit_principalLower, order, ← injective.eq_iff, ← le_iff_eq_or_lt]
      exact ⟨fun side => side.trans_lt above, greatest _⟩
    · change highs ∈ (extensionSubmasks (extensionAbove n r x) n).filter (upperMaskCheck n r)
      have bounded : highs < 2^n := extensionMask_bound _ _
      refine List.mem_filter.mpr ⟨mem_extensionSubmasks_iff.mpr ⟨bounded, ?_⟩, upperMaskCheck_iff.mpr ?_⟩
      · apply subset_mask_of_bits bounded
        intro i hi
        rw [testBit_extensionAbove]
        exact (order x i).mpr (above.trans ((highsBit i).mp hi))
      · intro i j ij hi
        exact (highsBit j).mpr (((highsBit i).mp hi).trans ((order i j).mp ij))

#print axioms lt_iff_through_common_dominator
#print axioms orderedParameters_total
#print axioms exists_attachmentParameters

end FiniteTopology.WeakDeletionSimultaneous
