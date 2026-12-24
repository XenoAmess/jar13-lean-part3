module

public import ThirteenBeatAnchorPrunedActual

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology WeakDeletionMaskedBeat

set_option maxHeartbeats 400000

private theorem vector_get_generated {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn (f := f) i.isLt

def sideHasForbiddenBeat {n : Nat} (side : Vector Nat n) (x mark : Fin n) : Bool :=
  let neighbors := side.get x
  (List.finRange n).any fun y =>
    (y != mark) && neighbors.testBit y &&
      faceSubset neighbors (side.get y ||| 2 ^ y.val)

theorem sideHasForbiddenBeat_sound {n : Nat} {side : Vector Nat n} {x mark : Fin n}
    (yes : sideHasForbiddenBeat side x mark = true) :
    ∃ y : Fin n, y ≠ mark ∧ (side.get x).testBit y.val = true ∧
      ∀ z : Fin n, (side.get x).testBit z.val = true →
        y = z ∨ (side.get y).testBit z.val = true := by
  obtain ⟨y,_,valid⟩ := List.any_eq_true.mp yes
  obtain ⟨⟨away,near⟩,covers⟩ := Bool.and_eq_true_iff.mp valid |>.imp_left Bool.and_eq_true_iff.mp
  refine ⟨y,by simpa only [bne_iff_ne] using away,near,fun z hz => ?_⟩
  have here := faceSubset_iff.mp covers z.val hz
  simpa only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
    ← Fin.ext_iff,or_comm] using here

def noForbiddenBeats {n : Nat} (upper lower : Vector Nat n) (mark : Fin n) : Bool :=
  (List.finRange n).all fun x => (x == mark) ||
    !(sideHasForbiddenBeat upper x mark || sideHasForbiddenBeat lower x mark)

theorem noForbiddenBeats_of_separated {r : Rows} {mark : Fin 13}
    (apart : separatedBeatsAbsent r mark) :
    noForbiddenBeats (upperMasks 13 r) (lowerMasks 13 r) mark = true := by
  apply List.all_eq_true.mpr
  intro x _
  by_cases h : x = mark
  · subst x
    simp
  · have impossible : (sideHasForbiddenBeat (upperMasks 13 r) x mark ||
        sideHasForbiddenBeat (lowerMasks 13 r) x mark) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      rcases Bool.or_eq_true_iff.mp yes with up | down
      · obtain ⟨d,nonmark,near,covers⟩ := sideHasForbiddenBeat_sound up
        exact apart x d h nonmark (Or.inl ⟨by simpa only [upperMasks,vector_get_generated,
          testBit_extensionAbove] using near,fun z edge => by
          have included := covers z (by simpa only [upperMasks,vector_get_generated,testBit_extensionAbove] using edge)
          simpa only [upperMasks,vector_get_generated,testBit_extensionAbove] using included⟩)
      · obtain ⟨d,nonmark,near,covers⟩ := sideHasForbiddenBeat_sound down
        exact apart x d h nonmark (Or.inr ⟨by simpa only [lowerMasks,vector_get_generated,
          testBit_extensionBelow] using near,fun z edge => by
          have included := covers z (by simpa only [lowerMasks,vector_get_generated,testBit_extensionBelow] using edge)
          simpa only [lowerMasks,vector_get_generated,testBit_extensionBelow,eq_comm] using included⟩)
    simp [impossible]

def bitPasses (upper lower : Vector Nat 13) (mark : Fin 13) : Bool :=
  !maskedBeat upper lower (fullMask 13) mark &&
    noForbiddenBeats upper lower mark && maskedWeak upper lower mark

theorem bitPasses_of_actual {r : Rows} {mark : Fin 13}
    (profile : passesWeakAnchorFilter r mark = true) :
    bitPasses (upperMasks 13 r) (lowerMasks 13 r) mark = true := by
  unfold passesWeakAnchorFilter at profile
  dsimp only at profile
  obtain ⟨prior, apart⟩ := Bool.and_eq_true_iff.mp profile
  obtain ⟨weak, nonbeat⟩ := Bool.and_eq_true_iff.mp prior
  have separated : separatedBeatsAbsent r mark := of_decide_eq_true apart
  unfold bitPasses
  rw [nonbeat, noForbiddenBeats_of_separated separated, weak]
  rfl

def bitPrunedRows (old : Rows) (mark : Fin 12) : List Rows :=
  let upper := upperMasks 12 old
  let lower := lowerMasks 12 old
  let proposed := (descriptorsAtCached upper lower mark).filter (prepareInsertionCheck old mark)
  (proposed.filter fun d => bitPasses (appendNeighbourMasks upper d.below d.above)
    (appendNeighbourMasks lower d.above d.below) mark.castSucc).map (appendDownUp 12 old)

theorem bit_scan_contains_exact_source {old : Rows} {mark : Fin 12} {d : DownUpDescriptor}
    (named : d ∈ descriptorsAt old mark) (passed : permittedInsertion old mark d = true)
    (profile : passesWeakAnchorFilter (appendDownUp 12 old d) mark.castSucc = true) :
    appendDownUp 12 old d ∈ bitPrunedRows old mark := by
  have listed : d ∈ descriptorsAtCached (upperMasks 12 old) (lowerMasks 12 old) mark := by
    rw [descriptorsAtCached_eq]
    exact named
  have check : prepareInsertionCheck old mark d = true :=
    (prepareInsertionCheck_eq old mark d).trans passed
  have bits : bitPasses (appendNeighbourMasks (upperMasks 12 old) d.below d.above)
      (appendNeighbourMasks (lowerMasks 12 old) d.above d.below) mark.castSucc = true := by
    rw [append_upper_masks, append_lower_masks]
    exact bitPasses_of_actual profile
  unfold bitPrunedRows
  exact List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨listed, check⟩, bits⟩, rfl⟩

theorem bit_scan_covers_pruned {old raw : Rows} {mark : Fin 12}
    (known : raw ∈ prunedMarkedRows old mark) : raw ∈ bitPrunedRows old mark := by
  unfold prunedMarkedRows at known
  dsimp only at known
  obtain ⟨d, valid, rfl⟩ := List.mem_map.mp known
  obtain ⟨withAnchor, accepted⟩ := List.mem_filter.mp valid
  obtain ⟨candidate, permitted⟩ := List.mem_filter.mp withAnchor
  have named : d ∈ descriptorsAt old mark := (descriptorsAtCached_eq old mark) ▸ candidate
  have passed : permittedInsertion old mark d = true :=
    (prepareInsertionCheck_eq old mark d).symm.trans permitted
  have profile : passesWeakAnchorFilter (appendDownUp 12 old d) mark.castSucc = true := by
    rwa [append_upper_masks, append_lower_masks] at accepted
  exact bit_scan_contains_exact_source named passed profile

#print axioms bit_scan_covers_pruned

#print axioms bit_scan_contains_exact_source

end ThirteenNoBeatLayout.OneBeatCore