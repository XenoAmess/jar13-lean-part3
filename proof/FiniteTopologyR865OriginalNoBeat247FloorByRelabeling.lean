module

public import FiniteTopologyR865OriginalNoBeat247FlatBase
public import FiniteTopologyR490ArchivedNoBeatStreamingPrefixes
public import FiniteTopologyR490FloorActualSurvivor

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

open Topology ObstructionStructure WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

private theorem original247_top_members {choices tops : List Nat} {k : Nat}
    (member : tops ∈ listsNondecreasing choices k) :
    tops.length = k ∧ ∀ m ∈ tops, m ∈ choices := by
  induction k generalizing choices tops with
  | zero =>
    simp only [listsNondecreasing, List.mem_singleton] at member
    subst tops
    simp
  | succ k ih =>
    rw [listsNondecreasing] at member
    obtain ⟨first, firstListed, suffix⟩ := List.mem_flatMap.mp member
    obtain ⟨rest, restListed, rfl⟩ := List.mem_map.mp suffix
    obtain ⟨length, members⟩ := ih restListed
    refine ⟨by simp [length], ?_⟩
    intro m mt
    rcases List.mem_cons.mp mt with rfl | mt
    · exact firstListed
    · exact (List.mem_filter.mp (members m mt)).1

theorem original247_floor_by_relabeling
    (transport : ∀ base ∈ prefixes 2 4, base ≠ original247FlatBase →
      ∀ tops ∈ listsNondecreasing (nextMasks base) 7,
      ∀ source : StrictOrder 13 (rowsFromLower 13 (base ++ tops)),
      minimaDegreeSorted 13 2 (rowsFromLower 13 (base ++ tops)) = true →
      ∃ rows : Rows, ∃ donor : StrictOrder 13 rows,
        R490FloorChecks.noBeatCheck 12 2 7 7 [] [] rows = true ∧
        minimaDegreeSorted 13 2 rows = true ∧
        Nonempty (CategoryOrder donor ≃o CategoryOrder source)) :
    ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P],
      Nat.card P = 13 → NoBeat P → ∀ mark : P, IsWeakPoint mark →
      (∀ y, (comparabilitySetoid P).r y mark) →
      HasOrdinaryCategory (WithLowerSet P) 7 →
      HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ mark}) 2 →
      ((minima P).card = 2 ∧ (middle P).card = 4 ∧ (maxima P).card = 7) → 4 ≤ (2 : Nat) := by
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
  have free := (noBeat_orderIso_iff e).mpr core
  let mark := e.symm x
  have hx : e mark = x := e.apply_symm_apply x
  have weakLocal := (isWeakPoint_orderIso_iff e mark).mpr (hx.symm ▸ point)
  by_cases flat : base = original247FlatBase
  · subst base
    obtain ⟨length, members⟩ := original247_top_members topsListed
    exact (noWeakPoint_of_original247FlatBase length members ord free mark weakLocal).elim
  · obtain ⟨donorRows, donorOrder, checked, donorSorted, ⟨relabel⟩⟩ :=
      transport base baseListed flat tops topsListed ord sorted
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
    have good : markedCoverFloorWithCore 12 4 [] donorRows = true := by
      simpa only [R490FloorChecks.noBeatCheck, gate, List.contains_nil, Bool.false_or] using checked
    have notBeat : ¬ (UpBeat donorMark ∨ DownBeat donorMark) :=
      fun h => h.elim (donorFree donorMark).1 (donorFree donorMark).2
    let targetIso : {y : CategoryOrder donorOrder // y ≠ donorMark} ≃o {y : P // y ≠ x} :=
      ⟨donorIso.toEquiv.subtypeEquiv (fun y => not_congr (by
        change (y = donorMark) ↔ (donorIso y = x)
        rw [← donorX, donorIso.injective.eq_iff])), donorIso.map_rel_iff'⟩
    have empty : TargetFloorBank 4 [] := by
      intro n b r order valid member
      simp at member
    exact floor_of_marked_cover_check donorOrder good empty donorMark donorWeak notBeat
      (after.of_homeomorph (lowerSetHomeomorph targetIso))

#print axioms original247_floor_by_relabeling

end FiniteTopology.WeakDeletionAddSixNoBeat
