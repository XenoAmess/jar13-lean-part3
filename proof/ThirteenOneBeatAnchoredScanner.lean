module

public import ThirteenOneBeatFastAnchor
public import FiniteTopologyLSWeakDeletionMaskedBeat
public import FiniteTopologyModernMarkedProfile

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology WeakDeletionMaskedBeat

def descriptorsAt {n : Nat} (r : Rows) (w : Fin n) : List DownUpDescriptor :=
  (((extensionSubmasks (extensionAbove n r w) n).filter (upperMaskCheck n r)).map
    (fun hi => ⟨extensionPrincipalLower n r w, hi⟩)) ++
  (((extensionSubmasks (extensionBelow n r w) n).filter (lowerMaskCheck n r)).map
    (fun lo => ⟨lo, extensionPrincipalUpper n r w⟩))

theorem mem_descriptorsAt_of_anchored {n : Nat} {r : Rows} {d : DownUpDescriptor}
    {w : Fin n} (ad : d.Admissible n r) (beat : AnchoredAt d r w) :
    d ∈ descriptorsAt r w := by
  have selected := (anchorMatches_iff w ad).mpr beat
  have comp : d.below = extensionPrincipalLower n r w ∨ d.above = extensionPrincipalUpper n r w := by
    simpa only [anchorMatches,Bool.or_eq_true,beq_iff_eq] using selected
  obtain ⟨loB,hiB,loC,hiC,cross⟩ := ad
  rcases comp with below | above
  · have rel (i : Fin n) (hi : d.above.testBit i = true) : strict r w i = true := by
      have low : d.below.testBit w = true := by
        rw [below]
        exact (testBit_principalLower r w w).mpr (Or.inl rfl)
      exact cross w i low hi
    have inside : d.above ∈ extensionSubmasks (extensionAbove n r w) n :=
      mem_extensionSubmasks_iff.mpr ⟨hiB,
        subset_mask_of_bits hiB (fun i => by simpa only [testBit_extensionAbove] using rel i)⟩
    apply List.mem_append_left _
    apply List.mem_map.mpr
    refine ⟨d.above,List.mem_filter.mpr ⟨inside,upperMaskCheck_iff.mpr hiC⟩,?_⟩
    cases d
    cases below
    rfl
  · have rel (i : Fin n) (lo : d.below.testBit i = true) : strict r i w = true := by
      have high : d.above.testBit w = true := by
        rw [above]
        exact (testBit_principalUpper r w w).mpr (Or.inl rfl)
      exact cross i w lo high
    have inside : d.below ∈ extensionSubmasks (extensionBelow n r w) n :=
      mem_extensionSubmasks_iff.mpr ⟨loB,
        subset_mask_of_bits loB (fun i => by simpa only [testBit_extensionBelow] using rel i)⟩
    apply List.mem_append_right _
    apply List.mem_map.mpr
    refine ⟨d.below,List.mem_filter.mpr ⟨inside,lowerMaskCheck_iff.mpr loC⟩,?_⟩
    cases d
    cases above
    rfl

def separatedBeatsAbsent (r : Rows) (mark : Fin 13) : Prop :=
  ∀ p q : Fin 13, p ≠ mark → q ≠ mark →
    ¬ ((strict r p q = true ∧
        ∀ z : Fin 13, strict r p z = true → q = z ∨ strict r q z = true) ∨
      (strict r q p = true ∧
        ∀ z : Fin 13, strict r z p = true → z = q ∨ strict r z q = true))

instance (r : Rows) (mark : Fin 13) : Decidable (separatedBeatsAbsent r mark) := by
  unfold separatedBeatsAbsent
  infer_instance

theorem separatedBeatsAbsent_of_actual {r : Rows} (ord : StrictOrder 13 r) (mark : CategoryOrder ord)
    (h : NoSameColorBeat (· = mark)) : separatedBeatsAbsent r mark := by
  intro p q away other beat
  have impossible := (noSameColorBeat_mark_iff mark).mp h (show CategoryOrder ord from p)
    (show CategoryOrder ord from q) away other
  exact impossible beat

def passesWeakAnchorFilter (r : Rows) (mark : Fin 13) : Bool :=
  let u := upperMasks 13 r
  let l := lowerMasks 13 r
  maskedWeak u l mark && !maskedBeat u l (fullMask 13) mark && decide (separatedBeatsAbsent r mark)

theorem passesWeakAnchorFilter_of_actual {r : Rows} (order : StrictOrder 13 r) (mark : CategoryOrder order)
    (weak : IsWeakPoint mark) (notBeat : ¬ (UpBeat mark ∨ DownBeat mark))
    (irred : NoSameColorBeat (· = mark)) :
    passesWeakAnchorFilter r mark = true := by
  have trueWeak : maskedWeak (upperMasks 13 r) (lowerMasks 13 r) mark = true :=
    (maskedWeak_iff order mark).mpr
      ((greedyWeakCheck_iff order List.nodup_range (fun _ => List.mem_range.mp) mark.val).mpr
        ((weakWithin_iff_isWeakPoint order mark).mpr weak))
  have falseBeat : maskedBeat (upperMasks 13 r) (lowerMasks 13 r) (fullMask 13) mark = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    let index : Fin 13 := mark
    change maskedBeat (upperMasks 13 r) (lowerMasks 13 r) (fullMask 13) index = true at yes
    rw [maskedBeat_eq,activePoints_fullMask] at yes
    exact notBeat ((beatWithin_full_iff order mark).mp yes)
  simp [passesWeakAnchorFilter, trueWeak, falseBeat, separatedBeatsAbsent_of_actual order mark irred]

def scannedMarkedRows (old : Rows) (mark : Fin 12) : List Rows :=
  ((descriptorsAt old mark).map (appendDownUp 12 old)).filter
    (fun r => passesWeakAnchorFilter r mark.castSucc)

theorem actual_anchored_row_in_scan {old : Rows} (baseOrder : StrictOrder 12 old)
    (mark : Fin 12) (desc : DownUpDescriptor)
    (listed : desc ∈ beatInsertionDescriptors 12 old) (anchored : AnchoredAt desc old mark)
    (ord : StrictOrder 13 (appendDownUp 12 old desc))
    (weak : IsWeakPoint (show CategoryOrder ord from mark.castSucc))
    (notBeat : ¬ (UpBeat (show CategoryOrder ord from mark.castSucc) ∨ DownBeat (show CategoryOrder ord from mark.castSucc)))
    (irreducible : NoSameColorBeat (fun x => x = (show CategoryOrder ord from mark.castSucc))) :
    appendDownUp 12 old desc ∈ scannedMarkedRows old mark :=
  List.mem_filter.mpr ⟨List.mem_map.mpr ⟨desc,mem_descriptorsAt_of_anchored
    (beatInsertionDescriptors_sound baseOrder listed).1 anchored,rfl⟩,
    passesWeakAnchorFilter_of_actual ord mark.castSucc weak notBeat irreducible⟩

#print axioms actual_anchored_row_in_scan

end ThirteenNoBeatLayout.OneBeatCore
