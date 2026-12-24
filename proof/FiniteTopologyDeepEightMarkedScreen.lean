module

public import FiniteTopologyDeepEightMarkedIrreducible436
public import FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.DeepEightScreen

open MarkedOrder WeakDeletionMaskedBeat Topology

/-- A candidate contributes a dominator only when it belongs to the full
strict neighborhood and its principal set contains that neighborhood. -/
def sideDominates {n : Nat} (side : Vector Nat n) (x d : Fin n) : Bool :=
  (side.get x).testBit d && faceSubset (side.get x) (side.get d ||| 2 ^ d.val)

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

def markedScreen {n : Nat} (r : Rows) (mark : Fin n) : Bool :=
  let upper := upperMasks n r
  let lower := lowerMasks n r
  let wrongDominator := (List.finRange n).any fun x =>
    (List.finRange n).any fun d =>
      (d != mark) && (sideDominates upper x d || sideDominates lower x d)
  !wrongDominator && maskedWeak upper lower mark

/-- Every true realization passes the mask screen used before the
ordinary-category and subdivision certificates. -/
theorem markedScreen_necessary {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    (profile : HasAtlasProfile (ofRows order mark) 8 2 8 1) :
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
      have equal : d = mark := deep_eight_ordinary_beat_dominator_eq_mark (ofRows order mark) size profile beat
      simp [equal] at away
    rw [no]
    rfl
  · obtain ⟨_, _, _, endpoints⟩ := profile
    obtain ⟨weak, _, _⟩ := endpoints.holds
    exact (maskedWeak_iff order mark).mpr
      ((greedyWeakCheck_iff order List.nodup_range (fun _ hi => List.mem_range.mp hi) mark).mpr
        ((weakWithin_iff_isWeakPoint order mark).mpr weak))

/-- Individual checked witnesses avoid searching every possible pair
on the vast majority of rejected extensions. -/
structure KnownDominator where
  below : Bool
  point : Fin 13
  witness : Fin 13

def KnownDominator.check (r : Rows) (mark : Fin 13) (data : KnownDominator) : Bool :=
  let mask := if data.below then extensionBelow 13 r else extensionAbove 13 r
  let nearby := mask data.point
  (data.witness != mark) && nearby.testBit data.witness &&
    faceSubset nearby (mask data.witness ||| 2 ^ data.witness.val)

theorem KnownDominator.rejects {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    (data : KnownDominator) (checked : data.check r mark = true) :
    ¬ HasAtlasProfile (ofRows order mark) 8 2 8 1 := by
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
  have equal : data.witness = mark := deep_eight_ordinary_beat_dominator_eq_mark
    (ofRows order mark) size profile beat
  have neq := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  simp [equal] at neq

theorem masked_weak_necessary {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    (profile : HasAtlasProfile (ofRows order mark) 8 2 8 1) :
    maskedWeak (upperMasks 13 r) (lowerMasks 13 r) mark = true :=
  (Bool.and_eq_true_iff.mp (markedScreen_necessary order mark profile)).2

#print axioms markedScreen_necessary
#print axioms KnownDominator.rejects
#print axioms masked_weak_necessary

end FiniteTopology.DeepEightScreen
