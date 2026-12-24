module

public import FiniteTopologyModernSevenDeepSeedForm
public import FiniteTopologyModernTwoSplitAppends
public import FiniteTopologyModernSevenSplitMaskTransport

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

open Topology DeepEightSeedForms

private theorem seedStrictCuts {r : Nat} (low : 5 ≤ r) (high : r ≤ 7) :
    ∀ i j : Fin 10, strict (rowsForSeed 7 r) i j = true → i.val < 3 ∧ 3 ≤ j.val := by
  interval_cases r <;> decide +kernel

private theorem singleton_mask_bit (m i : Fin 10) :
    (2 ^ m.val : Nat).testBit i = true ↔ i = m := by
  simp [Nat.testBit_two_pow,Fin.ext_iff,eq_comm]

/-- Every actual source admitting two successive ordinary beat deletions has
a checked split encoding over one of the ten-point extremal seeds. -/
theorem twelve_deep_seven_two_beat_rows (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) {b j : Nat} (actual : HasAtlasProfile M 7 2 b j)
    (y : M.Point) (first : UpBeat y ∨ DownBeat y)
    (oldZ : {p : M.Point // p ≠ y}) (second : UpBeat oldZ ∨ DownBeat oldZ) :
    ∃ r : Nat, 5 ≤ r ∧ r ≤ 7 ∧ ∃ (mark : Fin 10) (masks : Nat × Nat),
      masks ∈ splitPairs r mark ∧
        ∃ order : StrictOrder 12 (splitOrderRows r mark masks),
          ∃ lab : CategoryOrder order ≃o M.Point,
            lab mark.castSucc.castSucc = M.mark := by
  classical
  obtain ⟨z,yBeat,zBeat,shape⟩ := twelve_deep_seven_two_beat_splits M size actual y first oldZ second
  have awayY : M.mark ≠ y := shape.elim (fun h => h.1.ne.symm) (fun h => h.1.ne)
  have awayZ : M.mark ≠ z.val := shape.elim (fun h => h.2.1.ne.symm) (fun h => h.2.1.ne)
  have zParentBeat : UpBeat z ∨ DownBeat z := by
    let mark : {p : M.Point // p ≠ y} := ⟨M.mark,awayY⟩
    rcases zBeat with ⟨above,least⟩ | ⟨below,greatest⟩
    · exact Or.inl ⟨mark,above,fun p zp => least p.val zp⟩
    · exact Or.inr ⟨mark,below,fun p pz => greatest p.val pz⟩
  obtain ⟨r,low,high,seed,⟨coreIso⟩⟩ :=
    twelve_deep_seven_deep_seed_after_two_beats M size actual y first z zParentBeat
  let flat : {q : {p : M.Point // p ≠ y} // q ≠ z} ≃ {p : M.Point // p ≠ y ∧ p ≠ z.val} :=
    ⟨fun q => ⟨q.val.val,q.val.property,fun h => q.property (Subtype.ext h)⟩,
      fun p => ⟨⟨p.val,p.property.1⟩,fun h => p.property.2 (congrArg Subtype.val h)⟩,
      fun _ => rfl,fun _ => rfl⟩
  let labels : Fin 10 ≃ {p : M.Point // p ≠ y ∧ p ≠ z.val} := coreIso.toEquiv.trans flat
  let x := M.mark
  let mark := labels.symm ⟨x,awayY,awayZ⟩
  have atMark : (labels mark).val = x := congrArg Subtype.val (labels.apply_symm_apply _)
  have compares (i j : Fin 10) :
      strict (rowsForSeed 7 r) i j = true ↔ (labels i).val < (labels j).val :=
    coreIso.lt_iff_lt.symm
  have everyOld (p : M.Point) (py : p ≠ y) (pz : p ≠ z.val) :
      ∃ i : Fin 10, (labels i).val = p := by
    obtain ⟨i, same⟩ := labels.surjective ⟨p,py,pz⟩
    exact ⟨i,congrArg Subtype.val same⟩
  have labelledEq {i : Fin 10} (eq : (labels i).val = x) : i = mark :=
    labels.injective (Subtype.ext (eq.trans atMark.symm))
  rcases shape with lower | upper
  · obtain ⟨yx,zx,offY,offZ,covers,overlap⟩ := lower
    have hasBelow : ∃ i : Fin 10, (labels i).val < x := by
      obtain ⟨p,both,_⟩ := overlap
      obtain ⟨i, same⟩ := everyOld p both.1.ne both.2.ne
      exact ⟨i,same.symm ▸ both.1.trans yx⟩
    obtain ⟨j,jx⟩ := hasBelow
    have topMark : 3 ≤ mark.val :=
      (seedStrictCuts low high j mark ((compares j mark).mpr (atMark.symm ▸ jx))).2
    have top : IsMax x := by
      intro p xp
      rcases lt_or_eq_of_le xp with step | eq
      · obtain ⟨i, same⟩ := everyOld p
          (fun h => yx.not_ge (h ▸ step.le)) (fun h => zx.not_ge (h ▸ step.le))
        have step' : (labels mark).val < (labels i).val := by rwa [atMark,same]
        have bad := (seedStrictCuts low high mark i ((compares mark i).mpr step')).1
        omega
      · exact eq.ge
    have bits (i : Fin 10) : (seedNeighbours r mark).testBit i = true ↔ (labels i).val < x := by
      rw [seedNeighbours, if_neg (by omega), testBit_extensionBelow, compares i mark,atMark]
    have noDownY : ¬ DownBeat y := by
      rintro ⟨p,py,top⟩
      have eq := twelve_seven_two_beat_dominated_by_mark M size actual
        (show BeatDominatedBy y p from Or.inr ⟨py,top⟩)
      exact (py.trans yx).ne eq
    have noDownZ : ¬ DownBeat z.val := by
      rintro ⟨p,pz,top⟩
      have eq := twelve_seven_two_beat_dominated_by_mark M size actual
        (show BeatDominatedBy z.val p from Or.inr ⟨pz,top⟩)
      exact (pz.trans zx).ne eq
    let masks := numbered_split_masks (y := z.val) (z := y)
      (labels.trans ⟨fun p => ⟨p.val,p.property.symm⟩,
        fun p => ⟨p.val,p.property.symm⟩,fun _ => rfl,fun _ => rfl⟩)
      (seedNeighbours r mark) (by rw [seedNeighbours, if_neg (by omega)]; exact extensionBelow_bound ..)
      bits zx yx offZ offY (fun p px => (covers p px).symm)
      (by obtain ⟨p,both,selected⟩ := overlap; exact ⟨p,both.symm,fun q h => selected q h.symm⟩)
      noDownZ noDownY
    have yUp : ∀ p, y < p → x ≤ p := by
      rcases yBeat with ⟨_,least⟩ | ⟨bad,_⟩
      · exact least
      · exact (yx.not_ge bad.le).elim
    have zUp : ∀ p, z.val < p → x ≤ p := by
      rcases zBeat with ⟨_,least⟩ | ⟨bad,_⟩
      · exact least
      · exact (zx.not_ge bad.le).elim
    have ySide (i : Fin 10) : (2 ^ mark.val : Nat).testBit i = true ↔ y < (labels i).val := by
      rw [singleton_mask_bit]
      exact ⟨fun eq => eq.symm ▸ (atMark.symm ▸ yx), fun edge => labelledEq (le_antisymm (top (yUp _ edge)) (yUp _ edge))⟩
    have zSide (i : Fin 10) : (2 ^ mark.val : Nat).testBit i = true ↔ z.val < (labels i).val := by
      rw [singleton_mask_bit]
      exact ⟨fun eq => eq.symm ▸ (atMark.symm ▸ zx), fun edge => labelledEq (le_antisymm (top (zUp _ edge)) (zUp _ edge))⟩
    have markBound : 2 ^ mark.val < 2 ^ (10 : Nat) := Nat.pow_lt_pow_right (by decide) mark.isLt
    obtain ⟨ord,iso,preserves⟩ := two_append_orders_of_bit_comparisons seed y z coreIso
      ⟨masks.first,2^mark.val⟩ ⟨masks.second,2^mark.val⟩
      masks.firstBound markBound masks.secondBound markBound masks.firstBelow zSide masks.secondBelow ySide
      (fun h => offY h.le) (fun h => offZ h.le)
    have shapeEq : splitOrderRows r mark (masks.first,masks.second) =
        appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) ⟨masks.first,2^mark.val⟩)
          ⟨masks.second,2^mark.val⟩ := by
      simp [splitOrderRows,splitDescriptor,show ¬ mark.val < 3 by omega]
    have existsIso : ∃ h : StrictOrder 12 (splitOrderRows r mark (masks.first,masks.second)),
        ∃ lab : CategoryOrder h ≃o M.Point, lab mark.castSucc.castSucc = M.mark :=
      shapeEq.symm ▸ ⟨ord,iso,(preserves mark).trans atMark⟩
    obtain ⟨h,lab,fix⟩ := existsIso
    exact ⟨r,low,high,mark,(masks.first,masks.second),masks.mem_splitPairs,h,lab,fix⟩
  · obtain ⟨xy,xz,offZ,offY,covers,overlap⟩ := upper
    have hasAbove : ∃ i : Fin 10, x < (labels i).val := by
      obtain ⟨p,both,_⟩ := overlap
      obtain ⟨i, same⟩ := everyOld p both.1.ne.symm both.2.ne.symm
      exact ⟨i,same.symm ▸ xy.trans both.1⟩
    obtain ⟨j,xj⟩ := hasAbove
    have botMark : mark.val < 3 :=
      (seedStrictCuts low high mark j ((compares mark j).mpr (atMark.symm ▸ xj))).1
    have bot : IsMin x := by
      intro p px
      rcases lt_or_eq_of_le px with step | eq
      · obtain ⟨i, same⟩ := everyOld p
          (fun h => xy.not_ge (h ▸ step.le)) (fun h => xz.not_ge (h ▸ step.le))
        have step' : (labels i).val < (labels mark).val := by rwa [atMark,same]
        have bad := (seedStrictCuts low high i mark ((compares i mark).mpr step')).2
        omega
      · exact eq.ge
    have bits (i : Fin 10) : (seedNeighbours r mark).testBit i = true ↔ x < (labels i).val := by
      rw [seedNeighbours, if_pos botMark, testBit_extensionAbove, compares mark i,atMark]
    have noUpY : ¬ UpBeat y := by
      rintro ⟨p,yp,least⟩
      have eq := twelve_seven_two_beat_dominated_by_mark M size actual
        (show BeatDominatedBy y p from Or.inl ⟨yp,least⟩)
      exact (xy.trans yp).ne eq.symm
    have noUpZ : ¬ UpBeat z.val := by
      rintro ⟨p,zp,least⟩
      have eq := twelve_seven_two_beat_dominated_by_mark M size actual
        (show BeatDominatedBy z.val p from Or.inl ⟨zp,least⟩)
      exact (xz.trans zp).ne eq.symm
    let labels' : Fin 10 ≃ {p : M.Pointᵒᵈ // p ≠ OrderDual.toDual z.val ∧ p ≠ OrderDual.toDual y} :=
      labels.trans ⟨fun p => ⟨OrderDual.toDual p.val,p.property.symm⟩,
        fun p => ⟨OrderDual.ofDual p.val,p.property.symm⟩,fun _ => rfl, fun _ => rfl⟩
    let masks := numbered_split_masks (x := OrderDual.toDual x) labels' (seedNeighbours r mark)
      (by rw [seedNeighbours, if_pos botMark]; exact extensionAbove_bound ..)
      bits xz xy offY offZ (fun p px => (covers (OrderDual.ofDual p) px).symm)
      (by obtain ⟨p,both,selected⟩ := overlap; exact ⟨OrderDual.toDual p,both.symm,fun q h => selected _ h.symm⟩)
      noUpZ noUpY
    have yDown : ∀ p, p < y → p ≤ x := by
      rcases yBeat with ⟨bad,_⟩ | ⟨_, greatest⟩
      · exact (xy.not_ge bad.le).elim
      · exact greatest
    have zDown : ∀ p, p < z.val → p ≤ x := by
      rcases zBeat with ⟨bad,_⟩ | ⟨_, greatest⟩
      · exact (xz.not_ge bad.le).elim
      · exact greatest
    have ySide (i : Fin 10) : (2 ^ mark.val : Nat).testBit i = true ↔ (labels i).val < y := by
      rw [singleton_mask_bit]
      exact ⟨fun eq => eq.symm ▸ (atMark.symm ▸ xy), fun edge => labelledEq (le_antisymm (yDown _ edge) (bot (yDown _ edge)))⟩
    have zSide (i : Fin 10) : (2 ^ mark.val : Nat).testBit i = true ↔ (labels i).val < z.val := by
      rw [singleton_mask_bit]
      exact ⟨fun eq => eq.symm ▸ (atMark.symm ▸ xz), fun edge => labelledEq (le_antisymm (zDown _ edge) (bot (zDown _ edge)))⟩
    have markBound : 2 ^ mark.val < 2 ^ (10 : Nat) := Nat.pow_lt_pow_right (by decide) mark.isLt
    obtain ⟨ord,iso,preserves⟩ := two_append_orders_of_bit_comparisons seed y z coreIso
      ⟨2^mark.val,masks.first⟩ ⟨2^mark.val,masks.second⟩
      markBound masks.firstBound markBound masks.secondBound zSide masks.firstBelow ySide masks.secondBelow
      (fun h => offY h.le) (fun h => offZ h.le)
    have shapeEq : splitOrderRows r mark (masks.first,masks.second) =
        appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) ⟨2^mark.val,masks.first⟩)
          ⟨2^mark.val,masks.second⟩ := by
      simp [splitOrderRows,splitDescriptor,botMark]
    have existsIso : ∃ h : StrictOrder 12 (splitOrderRows r mark (masks.first,masks.second)),
        ∃ lab : CategoryOrder h ≃o M.Point, lab mark.castSucc.castSucc = M.mark :=
      shapeEq.symm ▸ ⟨ord,iso,(preserves mark).trans atMark⟩
    obtain ⟨h,lab,fix⟩ := existsIso
    exact ⟨r,low,high,mark,(masks.first,masks.second),masks.mem_splitPairs,h,lab,fix⟩

#print axioms twelve_deep_seven_two_beat_rows

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame