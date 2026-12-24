module

public import FiniteTopologyR865OriginalTwoBeatMarkFloor
public import FiniteTopologyR865OriginalPreservedAttachment
public import FiniteTopologyLSCommutingBeatDeletion

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open Topology WeakDeletionMaskedBeat R490FloorChecks

/-- A checked middle mark gives the same floor after inserting a beat
dominated away from that mark. The certificate is shared by all such
second attachments with this middle order and mark. -/
theorem ordinary_floor_of_preserved_middle_mark
    {n q : Nat} {r : Rows} {a : DownUpDescriptor} {targets : List Rows}
    (middle : StrictOrder (n+1) r)
    (full : StrictOrder (n+2) (appendDownUp (n+1) r a))
    (p w : Fin (n+1)) (separate : p ≠ w)
    (attached : a.IsBeatInsertionWith r w)
    (checked : markFloorCheck n q targets r p = true)
    (bank : TargetFloorBank q targets)
    (atMost : q ≤ 7)
    (before : HasOrdinaryCategory (WithLowerSet (CategoryOrder full)) 7)
    (weak : IsWeakPoint (show CategoryOrder full from p.castSucc))
    {b : Nat}
    (cover : HasCategoricalOpenCover
      (WithLowerSet {z : CategoryOrder full // z ≠ p.castSucc}) b) :
    q ≤ b := by
  let x : CategoryOrder full := p.castSucc
  let y : CategoryOrder full := Fin.last (n+1)
  have xy : x ≠ y := Fin.castSucc_ne_last p
  have other : (show CategoryOrder full from w.castSucc) ≠ x :=
    fun eq => separate (Fin.castSucc_injective (n+1) eq.symm)
  have beat : BeatDominatedBy y (show CategoryOrder full from w.castSucc) :=
    (appendDownUp_beatWitness_iff full w).mpr attached
  obtain ⟨_, ⟨src⟩, ⟨tgt⟩⟩ := beat.commute_weakDeletion other xy weak
  let old : CategoryOrder middle := p
  let lift := appendDownUpDeleteLastOrderIso middle full
  have atMark : lift old = (⟨x, xy⟩ : {z : CategoryOrder full // z ≠ y}) := rfl
  let markedLift :
      {z : CategoryOrder middle // z ≠ old} ≃o
        {z : {z : CategoryOrder full // z ≠ y} // z ≠ (⟨x, xy⟩ : {z : CategoryOrder full // z ≠ y})} :=
    ⟨lift.toEquiv.subtypeEquiv (fun z => not_congr (by
      rw [← atMark]
      exact ⟨fun eq => congrArg lift eq, fun eq => lift.injective eq⟩)),
      lift.map_rel_iff'⟩
  have coverMiddle := (cover.of_homotopyEquiv tgt.symm).of_homeomorph (lowerSetHomeomorph markedLift)
  have beforeMiddle := (before.of_homotopyEquiv src.symm).of_homeomorph (lowerSetHomeomorph lift)
  have weakMiddle : IsWeakPoint old :=
    (isWeakPoint_append_castSucc_iff_of_ne_attachment middle full w attached p separate).mp weak
  by_cases isBeat : UpBeat old ∨ DownBeat old
  · by_contra violation
    obtain ⟨fold⟩ := beatDeletion_lowerSubdivision_homotopyEquiv isBeat 0
    exact beforeMiddle.2 b (by omega) (coverMiddle.of_homotopyEquiv fold)
  · exact ordinary_floor_of_markFloorCheck middle old (by simpa [old] using checked)
      bank weakMiddle isBeat coverMiddle

#print axioms ordinary_floor_of_preserved_middle_mark

end FiniteTopology.WeakDeletionAddSixTwoBeat
