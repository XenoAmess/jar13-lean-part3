module

public import ThirteenOneBeatCoreFiniteCoordinates

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology

def AnchoredAt {n : Nat} (desc : DownUpDescriptor)
    (rows : Rows) (w : Fin n) : Prop :=
  ((∀ i : Fin n, desc.above.testBit i = true ↔ w = i ∨ strict rows w i = true) ∧
    ∀ i : Fin n, desc.below.testBit i = true → strict rows i w = true) ∨
  ((∀ i : Fin n, desc.below.testBit i = true ↔ i = w ∨ strict rows i w = true) ∧
    ∀ i : Fin n, desc.above.testBit i = true → strict rows w i = true)

private theorem beatWitness_iff_of_incidence {P : Type*} [PartialOrder P]
    {n : Nat} {r : Rows} {desc : DownUpDescriptor} {y : P} (value : Fin n → P)
    (injective : Function.Injective value)
    (identifies : ∀ z : P, z ≠ y → ∃ i : Fin n, value i = z)
    (less : ∀ i j : Fin n, strict r i j = true ↔ value i < value j)
    (lowerBits : ∀ i : Fin n, desc.below.testBit i = true ↔ value i < y)
    (upperBits : ∀ i : Fin n, desc.above.testBit i = true ↔ y < value i)
    (w : Fin n) :
    BeatDominatedBy y (value w) ↔ AnchoredAt desc r w := by
  have equal (i j : Fin n) : value i = value j ↔ i = j := ⟨fun eq => injective eq, congrArg value⟩
  constructor
  · rintro (⟨past, least⟩ | ⟨past, greatest⟩)
    · left
      refine ⟨fun i => ?_, fun i below => (less i w).mpr (((lowerBits i).mp below).trans past)⟩
      rw [upperBits, less, ← equal w i]
      exact ⟨fun h => le_iff_eq_or_lt.mp (least _ h),
        fun h => past.trans_le (le_iff_eq_or_lt.mpr h)⟩
    · right
      refine ⟨fun i => ?_, fun i above => (less w i).mpr (past.trans ((upperBits i).mp above))⟩
      rw [lowerBits, less, ← equal i w]
      exact ⟨fun h => le_iff_eq_or_lt.mp (greatest _ h),
        fun h => (le_iff_eq_or_lt.mpr h).trans_lt past⟩
  · rintro (⟨principal, _⟩ | ⟨principal, _⟩)
    · left
      refine ⟨(upperBits w).mp ((principal w).mpr (Or.inl rfl)), ?_⟩
      intro z upper
      obtain ⟨i, rfl⟩ := identifies z upper.ne.symm
      have witness := (principal i).mp ((upperBits i).mpr upper)
      exact le_iff_eq_or_lt.mpr (witness.imp ((equal w i).mpr) ((less w i).mp))
    · right
      refine ⟨(lowerBits w).mp ((principal w).mpr (Or.inl rfl)), ?_⟩
      intro z lower
      obtain ⟨i, rfl⟩ := identifies z lower.ne
      have witness := (principal i).mp ((lowerBits i).mpr lower)
      exact le_iff_eq_or_lt.mpr (witness.imp ((equal i w).mpr) ((less i w).mp))

/-- Under pinned labels, the incidence criterion identifies the actual
specified dominator of the inserted point. -/
theorem pinned_beatWitness_iff {P : Type*} [PartialOrder P] {n : Nat}
    {r : Rows} {order : StrictOrder n r} {y : P}
    {base : CategoryOrder order ≃o {p : P // p ≠ y}}
    (pin : PinnedDownUp order y base) (w : Fin n) :
    BeatDominatedBy y (base (show CategoryOrder order from w)).val ↔
      AnchoredAt pin.descriptor r w := by
  let value (i : Fin n) := (base (show CategoryOrder order from i)).val
  have identifies (z : P) (other : z ≠ y) : ∃ i : Fin n, value i = z := by
    obtain ⟨i, hi⟩ := base.surjective ⟨z, other⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  exact beatWitness_iff_of_incidence value (fun _ _ eq => base.injective (Subtype.ext eq))
    identifies (fun _ _ => base.lt_iff_lt.symm) pin.below_iff pin.above_iff w


instance {n : Nat} (desc : DownUpDescriptor) (r : Rows) (mark : Fin n) : Decidable (AnchoredAt desc r mark) := by
  unfold AnchoredAt
  infer_instance

theorem actual_eight_seven_oneBeat_source_has_anchored_coordinates (M : MarkedOrder.{0})
    (size : Nat.card M.Point = 13) (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (point : M.Point) (beat : UpBeat point ∨ DownBeat point)
    (core : NoBeat {z : M.Point // z ≠ point}) :
    ∃ r ∈ Normalized.validLayouts 8, ∃ mark : Fin 12,
      ∃ desc ∈ beatInsertionDescriptors 12 r, AnchoredAt desc r mark ∧
        ∃ ord : StrictOrder 13 (appendDownUp 12 r desc),
          ∃ labels : CategoryOrder ord ≃o M.Point,
            labels mark.castSucc = M.mark ∧ labels (Fin.last 12) = point := by
  obtain ⟨r,listed,ord,coreLabels,mark,pin,anchor⟩ :=
    actual_eight_seven_oneBeat_source_regrows_at_mark M size profile irreducible point beat core
  let encoded := encodePinnedDownUp ord point coreLabels
  have descriptor := encoded.mem_beatInsertionDescriptors beat
  have anchored := (pinned_beatWitness_iff encoded mark).mp anchor
  exact ⟨r, listed,mark,encoded.descriptor,descriptor,anchored,encoded.order,
    encoded.iso,(encoded.old mark).trans pin,encoded.last⟩

#print axioms actual_eight_seven_oneBeat_source_has_anchored_coordinates

end ThirteenNoBeatLayout.OneBeatCore
