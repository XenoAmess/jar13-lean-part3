module

public import FiniteTopologyDeepEightStrictDrop
public import FiniteTopologyDeepEightMarkedScreen

@[expose] public section

namespace FiniteTopology.DeepEightStrictDrop

open Topology MarkedOrder WeakDeletionMaskedBeat DeepEightScreen

theorem ordinary_beat_dominator_eq_mark (slot : Fin 3) {j : Nat}
    (M : MarkedOrder.{0}) [Finite M.Point] (size : Nat.card M.Point = 13)
    (profile : HasAtlasProfile M 8 2 (slot.val + 5) j)
    {y d : M.Point} (beat : BeatDominatedBy y d) : d = M.mark := by
  by_contra other
  have away : y ≠ M.mark := fun same =>
    mark_not_beat M (by have := slot.isLt; omega) profile (same ▸ beat.isBeat)
  exact (noSameColorBeat_mark_iff M.mark).mp (actual_irreducible slot M size profile)
    y d away other beat


private theorem sideDominates_spec {n : Nat} (side : Vector Nat n) (x d : Fin n)
    (test : sideDominates side x d = true) :
    (side.get x).testBit d = true ∧
      ∀ z : Fin n, (side.get x).testBit z = true → d = z ∨ (side.get d).testBit z = true := by
  obtain ⟨related, contained⟩ := Bool.and_eq_true_iff.mp test
  refine ⟨related, fun z hz => ?_⟩
  have bit := faceSubset_iff.mp contained z hz
  simpa only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    ← Fin.ext_iff, or_comm] using bit

private theorem vectorGetOfFn {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn (f := f) i.isLt

private theorem upperSideDominates_sound {n : Nat} {r : Rows} (order : StrictOrder n r) {x d : Fin n}
    (test : sideDominates (upperMasks n r) x d = true) :
    BeatDominatedBy (show CategoryOrder order from x) (show CategoryOrder order from d) := by
  have spec := sideDominates_spec (upperMasks n r) x d test
  apply Or.inl
  change strict r x d = true ∧
    ∀ z : Fin n, strict r x z = true → d = z ∨ strict r d z = true
  simpa only [upperMasks, vectorGetOfFn, testBit_extensionAbove] using spec

private theorem lowerSideDominates_sound {n : Nat} {r : Rows} (order : StrictOrder n r) {x d : Fin n}
    (test : sideDominates (lowerMasks n r) x d = true) :
    BeatDominatedBy (show CategoryOrder order from x) (show CategoryOrder order from d) := by
  have spec := sideDominates_spec (lowerMasks n r) x d test
  apply Or.inr
  change strict r d x = true ∧
    ∀ z : Fin n, strict r z x = true → z = d ∨ strict r z d = true
  simp only [lowerMasks, vectorGetOfFn, testBit_extensionBelow] at spec
  exact ⟨spec.1, fun z hz => (spec.2 z hz).imp Eq.symm id⟩

theorem strict_drop_markedScreen_necessary (slot : Fin 3) {j : Nat} {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    (profile : HasAtlasProfile (ofRows order mark) 8 2 (slot.val + 5) j) :
    markedScreen r mark = true := by
  classical
  let _ : Fintype (ofRows order mark).Point := inferInstanceAs (Fintype (Fin 13))
  have size : Nat.card (ofRows order mark).Point = 13 := Nat.card_fin _
  apply Bool.and_eq_true_iff.mpr
  constructor
  · let bad := (List.finRange 13).any fun x => (List.finRange 13).any fun d =>
      (d != mark) && (sideDominates (upperMasks 13 r) x d || sideDominates (lowerMasks 13 r) x d)
    change (!bad) = true
    have no : bad = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
      obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hx
      obtain ⟨away, side⟩ := Bool.and_eq_true_iff.mp hd
      have beat : BeatDominatedBy (show CategoryOrder order from x) (show CategoryOrder order from d) := by
        rcases Bool.or_eq_true_iff.mp side with up | down
        · exact upperSideDominates_sound order up
        · exact lowerSideDominates_sound order down
      have equal : d = mark := ordinary_beat_dominator_eq_mark slot (ofRows order mark) size profile beat
      simp [equal] at away
    rw [no]
    rfl
  · obtain ⟨_, _, _, endpoints⟩ := profile
    obtain ⟨weak, _, _⟩ := endpoints.holds
    exact (maskedWeak_iff order mark).mpr
      ((greedyWeakCheck_iff order List.nodup_range (fun _ hi => List.mem_range.mp hi) mark).mpr
        ((weakWithin_iff_isWeakPoint order mark).mpr weak))

theorem known_dominator_excludes (slot : Fin 3) {j : Nat} {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    (data : KnownDominator) (checked : data.check r mark = true) :
    ¬ HasAtlasProfile (ofRows order mark) 8 2 (slot.val + 5) j := by
  intro profile
  let _ : Finite (ofRows order mark).Point := inferInstanceAs (Finite (Fin 13))
  have size : Nat.card (ofRows order mark).Point = 13 := Nat.card_fin _
  have beat : BeatDominatedBy (show CategoryOrder order from data.point)
      (show CategoryOrder order from data.witness) := by
    by_cases lower : data.below = true
    · simp only [KnownDominator.check, lower, ite_true, Bool.and_eq_true_iff] at checked
      apply lowerSideDominates_sound order
      rw [sideDominates, lowerMasks, vectorGetOfFn, vectorGetOfFn]
      exact Bool.and_eq_true_iff.mpr ⟨checked.1.2, checked.2⟩
    · have notLower : data.below = false := Bool.eq_false_iff.mpr lower
      simp only [KnownDominator.check, notLower, Bool.false_eq_true, ite_false, Bool.and_eq_true_iff] at checked
      apply upperSideDominates_sound order
      rw [sideDominates, upperMasks, vectorGetOfFn, vectorGetOfFn]
      exact Bool.and_eq_true_iff.mpr ⟨checked.1.2, checked.2⟩
  have equal : data.witness = mark := ordinary_beat_dominator_eq_mark slot
    (ofRows order mark) size profile beat
  have neq := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  simp [equal] at neq


#print axioms ordinary_beat_dominator_eq_mark
#print axioms strict_drop_markedScreen_necessary
#print axioms known_dominator_excludes

end FiniteTopology.DeepEightStrictDrop
