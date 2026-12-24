module

public import ThirteenBeatAnchorPrunedScanner

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology

private theorem compare_mapped_beat {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {y d : P} (dominated : BeatDominatedBy y d) :
    BeatDominatedBy (e y) (e d) := by
  rcases dominated with ⟨lt,least⟩ | ⟨lt,greatest⟩
  · refine Or.inl ⟨e.strictMono lt,fun z higher => ?_⟩
    have known := least (e.symm z) (by simpa only [OrderIso.symm_apply_apply] using e.symm.strictMono higher)
    simpa only [OrderIso.apply_symm_apply] using e.monotone known
  · refine Or.inr ⟨e.strictMono lt,fun z lower => ?_⟩
    have known := greatest (e.symm z) (by simpa only [OrderIso.symm_apply_apply] using e.symm.strictMono lower)
    simpa only [OrderIso.apply_symm_apply] using e.monotone known

theorem encoded_exact_source_in_pruned_scan
    {P : Type*} [PartialOrder P] [Finite P] {t : P} {r : Rows}
    {ord : StrictOrder 12 r} {e : CategoryOrder ord ≃o {p : P // p ≠ t}}
    (pin : PinnedDownUp ord t e) (mark : Fin 12)
    (weak : IsWeakPoint (e mark).val)
    (notBeat : ¬ (UpBeat (e mark).val ∨ DownBeat (e mark).val))
    (irred : NoSameColorBeat (fun p => p = (e mark).val))
    (anchor : BeatDominatedBy t (e mark).val) :
    appendDownUp 12 r pin.descriptor ∈ prunedMarkedRows r mark := by
  classical
  let p : CategoryOrder pin.order := mark.castSucc
  have pinMark : pin.iso p = (e mark).val := pin.old mark
  have sideWeak := (isWeakPoint_orderIso_iff pin.iso p).mpr (pinMark.symm ▸ weak)
  have sideNonBeat : ¬ (UpBeat p ∨ DownBeat p) := by
    intro beat
    have carried : UpBeat (pin.iso p) ∨ DownBeat (pin.iso p) := by
      rcases beat with ⟨point,lt,least⟩ | ⟨point,lt,greatest⟩
      · have transported := compare_mapped_beat pin.iso (Or.inl ⟨lt,least⟩ : BeatDominatedBy p point)
        rcases transported with h | h
        · exact Or.inl ⟨pin.iso point,h.1,h.2⟩
        · exact Or.inr ⟨pin.iso point,h.1,h.2⟩
      · have transported := compare_mapped_beat pin.iso (Or.inr ⟨lt,greatest⟩ : BeatDominatedBy p point)
        rcases transported with h | h
        · exact Or.inl ⟨pin.iso point,h.1,h.2⟩
        · exact Or.inr ⟨pin.iso point,h.1,h.2⟩
    exact notBeat (pinMark ▸ carried)
  have sideIrred : NoSameColorBeat (fun q => q = p) := by
    apply (noSameColorBeat_mark_iff p).mpr
    intro y d away other dominated
    apply (noSameColorBeat_mark_iff (e mark).val).mp irred (pin.iso y) (pin.iso d)
    · exact fun h => away (pin.iso.injective (h.trans pinMark.symm))
    · exact fun h => other (pin.iso.injective (h.trans pinMark.symm))
    · exact compare_mapped_beat pin.iso dominated
  have rightOrientation := (pinned_beatWitness_iff pin mark).mp anchor
  have named := mem_descriptorsAt_of_anchored pin.admissible rightOrientation
  have opposite : NoSameColorBeat (fun q => (e mark).val = q) := by
    intro y d color q
    have eqEither : (y = (e mark).val) = (d = (e mark).val) :=
      propext ⟨fun ySame => (Eq.mp color ySame.symm).symm, fun dSame => (Eq.mpr color dSame.symm).symm⟩
    exact irred y d eqEither q
  have passed := encoded_insertion_passes_interference_filter pin mark notBeat opposite anchor
  exact pruned_scan_contains_exact_source named passed (passesWeakAnchorFilter_of_actual pin.order p
    sideWeak sideNonBeat sideIrred)

#print axioms encoded_exact_source_in_pruned_scan

end ThirteenNoBeatLayout.OneBeatCore
