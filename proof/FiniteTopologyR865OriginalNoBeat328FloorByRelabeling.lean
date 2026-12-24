module

public import FiniteTopologyR865Original247RelabelingCanary
public import FiniteTopologyR865OriginalNoBeat13SmallSourceCover
public import FiniteTopologyR865OriginalNoBeat13SmallRawTargetFloor
public import FiniteTopologyR490FloorActualSurvivor
public import FiniteTopologyR490ArchivedNoBeatStreamingPrefixes

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

open Topology ObstructionStructure WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

structure Original328Transfer where
  sourceTops : List Nat
  donorBase : List Nat
  donorTops : List Nat
  permutation : List Nat

def Original328Transfer.relabel (base : List Nat) (entry : Original328Transfer) :
    WeakDeletionAddSixTwoBeatRawFloor7.ArchivedRelabeling :=
  ⟨rowsFromLower 13 (base ++ entry.sourceTops),
    rowsFromLower 13 (entry.donorBase ++ entry.donorTops), entry.permutation⟩

def Original328Transfer.check (base : List Nat) (entry : Original328Transfer) : Bool :=
  (entry.relabel base).check && minimaDegreeSorted 13 3 (entry.relabel base).model

theorem original328_donor_of_checked_transfer {base : List Nat} {entry : Original328Transfer}
    (accepted : entry.check base = true)
    (tested : noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
      originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 (entry.donorBase ++ entry.donorTops)) = true)
    (source : StrictOrder 13 (rowsFromLower 13 (base ++ entry.sourceTops))) :
    ∃ rows : Rows, ∃ donor : StrictOrder 13 rows,
      rows.length = 13 ∧
      R490FloorChecks.noBeatCheck 12 3 8 7 originalNoBeat13SmallSourceKeys
        originalNoBeat13SmallTargetRows rows = true ∧
      minimaDegreeSorted 13 3 rows = true ∧
      Nonempty (CategoryOrder donor ≃o CategoryOrder source) := by
  simp only [Original328Transfer.check, Bool.and_eq_true] at accepted
  obtain ⟨relabeled, degree⟩ := accepted
  have rawSize : (entry.relabel base).raw.length = 13 := by simp [Original328Transfer.relabel, rowsFromLower]
  obtain ⟨donor, ⟨iso⟩⟩ := original247_orderIso_of_archived_relabeling rawSize source relabeled
  let toSource := @OrderIso.symm (CategoryOrder source) (CategoryOrder donor)
    source.toPartialOrder.toLE donor.toPartialOrder.toLE iso
  have donorSize : (entry.relabel base).model.length = 13 := by simp [Original328Transfer.relabel, rowsFromLower]
  simp only [R490FloorChecks.noBeatCheckFast_eq, R490FloorChecks.rowsFromLowerFast_eq] at tested
  exact ⟨_, donor, donorSize, tested, degree, ⟨toSource⟩⟩

theorem original328_floor_by_relabeling
    (transport : ∀ base ∈ prefixes 3 2,
      ∀ tops ∈ listsNondecreasing (nextMasks base) 8,
      ∀ source : StrictOrder 13 (rowsFromLower 13 (base ++ tops)),
      minimaDegreeSorted 13 3 (rowsFromLower 13 (base ++ tops)) = true →
      ∃ rows : Rows, ∃ donor : StrictOrder 13 rows,
        rows.length = 13 ∧
        R490FloorChecks.noBeatCheck 12 3 8 7 originalNoBeat13SmallSourceKeys
          originalNoBeat13SmallTargetRows rows = true ∧
        minimaDegreeSorted 13 3 rows = true ∧
        Nonempty (CategoryOrder donor ≃o CategoryOrder source)) :
    ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P],
      Nat.card P = 13 → NoBeat P → ∀ mark : P, IsWeakPoint mark →
      (∀ y, (comparabilitySetoid P).r y mark) →
      HasOrdinaryCategory (WithLowerSet P) 7 →
      HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ mark}) 2 →
      ((minima P).card = 3 ∧ (middle P).card = 2 ∧ (maxima P).card = 8) → 4 ≤ (2 : Nat) := by
  intro P _ _ _ size core x point connected before after shape
  obtain ⟨mins, mids, maxs⟩ := shape
  classical
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := not_isolated_of_connected x connected
  obtain ⟨rows, found, sorted, modeled⟩ :=
    covers_of_levels_sorted_minima core noIsolated mins mids maxs
  obtain ⟨base, baseListed, topRows⟩ := List.mem_flatMap.mp found
  obtain ⟨tops, topsListed, rfl⟩ := List.mem_map.mp topRows
  obtain ⟨ord, ⟨e⟩⟩ := modeled
  obtain ⟨donorRows, donorOrder, donorSize, checked, donorSorted, ⟨relabel⟩⟩ :=
    transport base baseListed tops topsListed ord sorted
  let donorIso := relabel.trans e
  have donorFree := (noBeat_orderIso_iff donorIso).mpr core
  let donorMark := donorIso.symm x
  have donorX : donorIso donorMark = x := donorIso.apply_symm_apply x
  have donorWeak := (isWeakPoint_orderIso_iff donorIso donorMark).mpr (donorX.symm ▸ point)
  have conn (i : CategoryOrder donorOrder) :
      (comparabilitySetoid (CategoryOrder donorOrder)).r i donorMark := by
    let rel (x y : P) := x ≤ y ∨ y ≤ x
    have route : Relation.ReflTransGen rel (donorIso i) x := connected (donorIso i)
    have lifted : (comparabilitySetoid (CategoryOrder donorOrder)).r
        (donorIso.symm (donorIso i)) (donorIso.symm x) :=
      Relation.ReflTransGen.lift donorIso.symm
        (fun _ _ h => h.imp (fun le => donorIso.symm.monotone le) (fun le => donorIso.symm.monotone le))
        (donorIso i) x route
    simpa only [OrderIso.symm_apply_apply] using lifted
  have old := before.of_homeomorph (lowerSetHomeomorph donorIso)
  have gate := coreValid (a := 7) donorOrder (by decide) donorSorted
    (count_of_iso donorOrder donorIso maxs) donorFree donorMark conn old
  simp only [R490FloorChecks.noBeatCheck, gate, Bool.false_or, Bool.or_eq_true] at checked
  rcases checked with listed | good
  · exact (old.2 6 (by decide)
      (originalNoBeat13SmallSourceCover donorOrder donorSize (List.contains_iff_mem.mp listed))).elim
  have notBeat : ¬ (UpBeat donorMark ∨ DownBeat donorMark) :=
    fun h => h.elim (donorFree donorMark).1 (donorFree donorMark).2
  let targetIso : {y : CategoryOrder donorOrder // y ≠ donorMark} ≃o {y : P // y ≠ x} :=
    ⟨donorIso.toEquiv.subtypeEquiv (fun y => not_congr (by
      change (y = donorMark) ↔ (donorIso y = x)
      rw [← donorX, donorIso.injective.eq_iff])), donorIso.map_rel_iff'⟩
  exact floor_of_marked_cover_check donorOrder good original_noBeat13SmallTargetFloor donorMark donorWeak notBeat
    (after.of_homeomorph (lowerSetHomeomorph targetIso))

#print axioms original328_donor_of_checked_transfer
#print axioms original328_floor_by_relabeling

end FiniteTopology.WeakDeletionAddSixNoBeat
