module

public import FiniteTopologyDeepEightClosedIntermediateComplete
public import FiniteTopologyDeepEightStrictDropTwelve
import all FiniteTopologyDeepEightMarkedScreen
import all FiniteTopologyDeepEightOldDominatorGate
import all FiniteTopologyDeepEightOldDominatorBranches
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.DeepEightScreen

open MarkedOrder WeakDeletionMaskedBeat Topology
open private FiniteTopology.DeepEightScreen.lowerSideDominates_sound
  FiniteTopology.DeepEightScreen.upperSideDominates_sound
  from FiniteTopologyDeepEightMarkedScreen
open private FiniteTopology.DeepEightScreen.append_dominator_bits
  from FiniteTopologyDeepEightOldDominatorGate
open private FiniteTopology.DeepEightScreen.avoided_bit_in_submask
  from FiniteTopologyDeepEightOldDominatorBranches

theorem KnownDominator.rejectsIrreducible {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    (data : KnownDominator) (checked : data.check r mark = true)
    (nonBeat : ¬ (UpBeat (P := CategoryOrder order) mark ∨ DownBeat (P := CategoryOrder order) mark)) :
    ¬ NoSameColorBeat (fun p : CategoryOrder order => p = mark) := by
  intro rigid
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
  have away : data.point ≠ mark := fun equal => nonBeat (equal ▸ beat.isBeat)
  have other : data.witness ≠ mark := bne_iff_ne.mp
    ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1)
  exact (noSameColorBeat_mark_iff (show CategoryOrder order from mark)).mp rigid
    data.point data.witness away other beat

theorem OldDominator.rejectsIrreducible (claim : OldDominator) {r : Rows} {mark : Fin 12} {d : DownUpDescriptor}
    (old : claim.holds r mark = true) (spared : claim.survives d = true)
    (ord : StrictOrder 13 (appendDownUp 12 r d))
    (nonBeat : ¬ (UpBeat (P := CategoryOrder ord) mark.castSucc ∨
      DownBeat (P := CategoryOrder ord) mark.castSucc)) :
    ¬ NoSameColorBeat (fun p : CategoryOrder ord => p = mark.castSucc) := by
  let cert : KnownDominator := ⟨claim.lower, claim.point.castSucc, claim.witness.castSucc⟩
  refine cert.rejectsIrreducible ord mark.castSucc ?_ nonBeat
  have badMark : (claim.witness.castSucc != mark.castSucc) = true := by
    have different := bne_iff_ne.mp ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp old).1).1)
    exact bne_iff_ne.mpr (fun eq => different (Fin.ext (congrArg (fun i : Fin 13 => i.val) eq)))
  by_cases lower : claim.lower = true
  · simp only [OldDominator.holds, OldDominator.survives, lower, ite_true, Bool.and_eq_true_iff] at old spared
    have implication : d.above.testBit claim.point = true → d.above.testBit claim.witness = true := by
      intro bit
      simpa [bit] using spared
    have intact := append_dominator_bits (x := claim.witness) old.1.2 old.2 implication
    have first : extensionBelow 13 (appendDownUp 12 r d) claim.point.val =
        appendMaskBit (extensionBelow 12 r claim.point) (d.above.testBit claim.point) 12 := by
      simpa only [appendedLowerMask, Fin.lastCases_castSucc, Fin.val_castSucc] using
        (appendedLowerMask_eq r d claim.point.castSucc).symm
    have second : extensionBelow 13 (appendDownUp 12 r d) claim.witness.val =
        appendMaskBit (extensionBelow 12 r claim.witness) (d.above.testBit claim.witness) 12 := by
      simpa only [appendedLowerMask, Fin.lastCases_castSucc, Fin.val_castSucc] using
        (appendedLowerMask_eq r d claim.witness.castSucc).symm
    unfold KnownDominator.check
    simp only [cert, lower, ite_true, Fin.val_castSucc, first, second]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨badMark, intact.1⟩, intact.2⟩
  · have up : claim.lower = false := Bool.eq_false_iff.mpr lower
    simp only [OldDominator.holds, OldDominator.survives, up, Bool.false_eq_true, ite_false,
      Bool.and_eq_true_iff] at old spared
    have implication : d.below.testBit claim.point = true → d.below.testBit claim.witness = true := by
      intro bit
      simpa [bit] using spared
    have intact := append_dominator_bits (x := claim.witness) old.1.2 old.2 implication
    have first : extensionAbove 13 (appendDownUp 12 r d) claim.point.val =
        appendMaskBit (extensionAbove 12 r claim.point) (d.below.testBit claim.point) 12 := by
      simpa only [appendedUpperMask, Fin.lastCases_castSucc, Fin.val_castSucc] using
        (appendedUpperMask_eq r d claim.point.castSucc).symm
    have second : extensionAbove 13 (appendDownUp 12 r d) claim.witness.val =
        appendMaskBit (extensionAbove 12 r claim.witness) (d.below.testBit claim.witness) 12 := by
      simpa only [appendedUpperMask, Fin.lastCases_castSucc, Fin.val_castSucc] using
        (appendedUpperMask_eq r d claim.witness.castSucc).symm
    unfold KnownDominator.check
    simp only [cert, up, Bool.false_eq_true, ite_false, Fin.val_castSucc, first, second]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨badMark, intact.1⟩, intact.2⟩

theorem OldDominator.rejectsIrreduciblePrincipalLower (claim : OldDominator) {r : Rows} {mark : Fin 12}
    (blocked : claim.blocksPrincipalLower r mark = true)
    {d : DownUpDescriptor} (member : d ∈ principalLowerDescriptors r mark)
    (order : StrictOrder 13 (appendDownUp 12 r d))
    (nonBeat : ¬ (UpBeat (P := CategoryOrder order) mark.castSucc ∨
      DownBeat (P := CategoryOrder order) mark.castSucc)) :
    ¬ NoSameColorBeat (fun p : CategoryOrder order => p = mark.castSucc) := by
  obtain ⟨permitted, condition⟩ := Bool.and_eq_true_iff.mp blocked
  obtain ⟨upper, valid, rfl⟩ := List.mem_map.mp member
  by_cases lower : claim.lower = true
  · have smaller := (mem_extensionSubmasks_iff.mp (List.mem_filter.mp valid).1).2
    have off : upper.testBit claim.point = false :=
      avoided_bit_in_submask smaller (by simpa only [lower, ite_true] using condition)
    exact claim.rejectsIrreducible permitted (by simp [OldDominator.survives, lower, off]) order nonBeat
  · have up : claim.lower = false := Bool.eq_false_iff.mpr lower
    exact claim.rejectsIrreducible permitted
      (by simpa only [OldDominator.survives, up, Bool.false_eq_true, ite_false] using condition) order nonBeat

theorem OldDominator.rejectsIrreduciblePrincipalUpper (claim : OldDominator) {r : Rows} {mark : Fin 12}
    (blocked : claim.blocksPrincipalUpper r mark = true)
    {d : DownUpDescriptor} (member : d ∈ principalUpperDescriptors r mark)
    (order : StrictOrder 13 (appendDownUp 12 r d))
    (nonBeat : ¬ (UpBeat (P := CategoryOrder order) mark.castSucc ∨
      DownBeat (P := CategoryOrder order) mark.castSucc)) :
    ¬ NoSameColorBeat (fun p : CategoryOrder order => p = mark.castSucc) := by
  obtain ⟨permitted, condition⟩ := Bool.and_eq_true_iff.mp blocked
  obtain ⟨lowerMask, valid, rfl⟩ := List.mem_map.mp member
  by_cases lower : claim.lower = true
  · exact claim.rejectsIrreducible permitted (by simpa only [OldDominator.survives, lower, ite_true] using condition) order nonBeat
  · have up : claim.lower = false := Bool.eq_false_iff.mpr lower
    have smaller := (mem_extensionSubmasks_iff.mp (List.mem_filter.mp valid).1).2
    have off : lowerMask.testBit claim.point = false :=
      avoided_bit_in_submask smaller (by simpa only [up, Bool.false_eq_true, ite_false] using condition)
    exact claim.rejectsIrreducible permitted (by simp [OldDominator.survives, up, off]) order nonBeat

/-- An ordinary-category drop cannot occur on deleting an ordinary beat mark. -/
theorem mark_not_beat_at_strict_drop (M : MarkedOrder.{0}) [Finite M.Point]
    {b j : Nat} (lower : b < 8) (actual : HasAtlasProfile M 8 2 b j) :
    ¬ (UpBeat M.mark ∨ DownBeat M.mark) := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  intro beat
  obtain ⟨_, _, _, endpoints⟩ := actual
  obtain ⟨_, before, after⟩ := endpoints.holds
  have same : 8 = b := ((orderCategoryDepthAt_iff_of_beatDeletion beat).mp before).1.unique after.1
  omega

/-- In a strict drop the last inserted beat vertex must fold to the retained mark. -/
theorem last_insertion_at_mark_for_strict_drop (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 13) {b j : Nat} (lower : b < 8)
    (actual : HasAtlasProfile M 8 2 b j)
    {r : Rows} {d : DownUpDescriptor} (order : StrictOrder 13 (appendDownUp 12 r d))
    (label : CategoryOrder order ≃o M.Point) {mark : Fin 13} (markMatches : label mark = M.mark)
    (listed : d ∈ beatInsertionDescriptors 12 r) :
    ∃ w : Fin 12, mark = w.castSucc ∧ d ∈ beatInsertionDescriptorsAt 12 r w := by
  obtain ⟨w, atW⟩ := mem_beatInsertionDescriptors_iff_exists_at.mp listed
  have beat := (beatInsertionDescriptorsAt_dominated order atW).of_orderIso label
  have noBeat := mark_not_beat_at_strict_drop M lower actual
  have rigid := DeepEightStrictDrop.marked_irreducible_at_any_strict_drop M size lower actual
  have dominator : label (show CategoryOrder order from w.castSucc) = M.mark := by
    by_contra other
    have away : label (show CategoryOrder order from Fin.last 12) ≠ M.mark :=
      fun equal => noBeat (equal ▸ beat.isBeat)
    exact (noSameColorBeat_mark_iff M.mark).mp rigid _ _ away other beat
  exact ⟨w, label.injective (markMatches.trans dominator.symm), atW⟩

/-- The original closed-intermediate certificates also exclude every strict drop. -/
theorem ClosedIntermediateWitness.excludesStrictDrop (w : ClosedIntermediateWitness)
    (checked : w.check = true) {d : DownUpDescriptor}
    (listed : d ∈ beatInsertionDescriptorsAt 12 w.base 11)
    (order : StrictOrder 13 (appendDownUp 12 w.base d))
    {b j : Nat} (lower : b < 8) :
    ¬ HasAtlasProfile (ofRows order 11) 8 2 b j := by
  intro profile
  let _ : Finite (ofRows order 11).Point := inferInstanceAs (Finite (Fin 13))
  have size : Nat.card (ofRows order 11).Point = 13 := Nat.card_fin _
  have rigid := DeepEightStrictDrop.marked_irreducible_at_any_strict_drop (ofRows order 11) size lower profile
  have nonBeat := mark_not_beat_at_strict_drop (ofRows order 11) lower profile
  obtain ⟨bottom, top⟩ := Bool.and_eq_true_iff.mp checked
  exact (at_mark_in_a_principal_branch listed).elim
    (fun member => w.lower.rejectsIrreduciblePrincipalLower bottom member order nonBeat rigid)
    (fun member => w.upper.rejectsIrreduciblePrincipalUpper top member order nonBeat rigid)

/-- Each member of the previously verified 509-row list excludes strict drops. -/
theorem listed_closed_intermediate_excludes_strict_drop {r : Rows}
    (listed : r ∈ closedIntermediateRows) {d : DownUpDescriptor}
    (allowed : d ∈ beatInsertionDescriptorsAt 12 r 11)
    (order : StrictOrder 13 (appendDownUp 12 r d)) {b j : Nat} (lower : b < 8) :
    ¬ HasAtlasProfile (ofRows order 11) 8 2 b j := by
  obtain ⟨batch, _, rowListed⟩ := List.mem_flatMap.mp listed
  obtain ⟨claim, located, rfl⟩ := List.mem_map.mp rowListed
  exact claim.excludesStrictDrop (List.all_eq_true.mp batch.property claim located) allowed order lower

#print axioms last_insertion_at_mark_for_strict_drop
#print axioms listed_closed_intermediate_excludes_strict_drop
#print axioms KnownDominator.rejectsIrreducible
#print axioms OldDominator.rejectsIrreducible
#print axioms OldDominator.rejectsIrreduciblePrincipalLower
#print axioms OldDominator.rejectsIrreduciblePrincipalUpper
#print axioms ClosedIntermediateWitness.excludesStrictDrop

end FiniteTopology.DeepEightScreen
