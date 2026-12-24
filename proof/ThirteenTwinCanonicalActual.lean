module

public import ThirteenTwinCanonicalRoutes
public import ThirteenBeatChainCertificates

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology
open FiniteTopology.WeakTwoBlockDrop (deleteMarkOrderIso labelLE)

theorem ordered_relabel_retains_anchored_scan
    {P : Type} [PartialOrder P] [Finite P] {r : Rows} {x : P}
    (oldOrder : StrictOrder 12 r) (mark : Fin 12)
    (base : CategoryOrder oldOrder ≃o {z : P // z ≠ x})
    (weak : IsWeakPoint (base mark).val)
    (notBeat : ¬ (UpBeat (base mark).val ∨ DownBeat (base mark).val))
    (irred : NoSameColorBeat (fun w => w = (base mark).val))
    (anchor : BeatDominatedBy x (base mark).val) :
    ∃ raw ∈ prunedMarkedRows r mark, twinCanonicalRow r mark raw ∧
      ∃ ord : StrictOrder 13 raw, ∃ label : CategoryOrder ord ≃o P,
        label mark.castSucc = (base mark).val := by
  obtain ⟨replacement,fixed,ordered⟩ := exists_pinned_with_ordered_twins oldOrder mark base
  let pin := encodePinnedDownUp oldOrder x replacement
  have onMark : (replacement mark).val = (base mark).val := congrArg Subtype.val fixed
  have scan := encoded_exact_source_in_pruned_scan pin mark (onMark.symm ▸ weak)
    (onMark.symm ▸ notBeat) (onMark.symm ▸ irred) (onMark.symm ▸ anchor)
  exact ⟨appendDownUp 12 r pin.descriptor,scan,twin_canonical_append ordered,pin.order,pin.iso,
    (pin.old mark).trans onMark⟩

theorem normalize_actual_pruned_route (M : MarkedOrder.{0})
    (profile : MarkedOrder.HasAtlasProfile M 8 1 7 1)
    (irred : NoSameColorBeat (fun z : M.Point => z = M.mark))
    {old raw : Rows} {mark : Fin 12}
    (scan : raw ∈ prunedMarkedRows old mark)
    (ord : StrictOrder 13 raw) (labels : CategoryOrder ord ≃o M.Point)
    (pinned : labels mark.castSucc = M.mark)
    (first : M.Point) (reduced : labels (Fin.last 12) = first) (beat : UpBeat first ∨ DownBeat first) :
    ∃ normalized ∈ prunedMarkedRows old mark, twinCanonicalRow old mark normalized ∧
      ∃ order : StrictOrder 13 normalized, ∃ newLabels : CategoryOrder order ≃o M.Point,
        newLabels mark.castSucc = M.mark := by
  classical
  have nonbeat := marked_profile_eight_seven_mark_nonbeat M profile
  have away : first ≠ M.mark := fun h => nonbeat (h ▸ beat)
  have anchored : BeatDominatedBy first M.mark := by
    rcases beat with ⟨w,edge,least⟩ | ⟨w,edge,greatest⟩
    · by_cases same : w = M.mark
      · subst w
        exact Or.inl ⟨edge,least⟩
      · exact ((noSameColorBeat_mark_iff M.mark).mp irred first w away same (Or.inl ⟨edge,least⟩)).elim
    · by_cases same : w = M.mark
      · subst w
        exact Or.inr ⟨edge,greatest⟩
      · exact ((noSameColorBeat_mark_iff M.mark).mp irred first w away same (Or.inr ⟨edge,greatest⟩)).elim
  obtain ⟨_,finite,_,profiles⟩ := profile
  letI : Finite M.Point := finite
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have data := MarkedOrder.WeakDeletionProfiles.holds profiles
  unfold prunedMarkedRows at scan
  dsimp only at scan
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp scan
  subst first
  let originalOrder : StrictOrder 12 old := ⟨by
    intro i
    simpa only [appendDownUp_old_old] using ord.irrefl i.castSucc, by
    intro i j k ij jk
    have lifted := ord.trans i.castSucc j.castSucc k.castSucc
    rw [appendDownUp_old_old,appendDownUp_old_old,appendDownUp_old_old] at lifted
    exact lifted ij jk⟩
  let before : CategoryOrder originalOrder ≃o {z : CategoryOrder ord // z ≠ Fin.last 12} :=
    deleteMarkOrderIso ord originalOrder (Fin.last 12) (by
      intro a b
      simp only [labelLE,Fin.succAbove_last_apply,Fin.castSucc_inj,appendDownUp_old_old])
  let base : CategoryOrder originalOrder ≃o {z : M.Point // z ≠ labels (Fin.last 12)} :=
    before.trans (complementOrderIso labels (Fin.last 12))
  have onMark : (base (show CategoryOrder originalOrder from mark)).val = M.mark := by
    change labels ((Fin.last 12).succAbove mark) = M.mark
    rw [Fin.succAbove_last_apply]
    exact pinned
  obtain ⟨normal,seen,ordered,checked,e,pinsAgain⟩ := ordered_relabel_retains_anchored_scan originalOrder mark base
    (onMark.symm ▸ data.1) (onMark.symm ▸ nonbeat) (onMark.symm ▸ irred) (onMark.symm ▸ anchored)
  exact ⟨normal,seen,ordered,checked,e,pinsAgain.trans onMark⟩

#print axioms normalize_actual_pruned_route

end ThirteenNoBeatLayout.OneBeatCore