module

public import FiniteTopologyR490FloorCoreSoundness
public import FiniteTopologyR490FloorMarkedCover
public import FiniteTopologyR490ArchivedCoverGate
public import FiniteTopologySharpRiseElementary

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open Topology ObstructionStructure WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 22000
set_option maxHeartbeats 0

private theorem length_of_layout {m t k : Nat} {r : Rows} (h : r ∈ layouts m t k) :
    r.length = m+t+k := by
  obtain ⟨base,_,found⟩ := List.mem_flatMap.mp h
  obtain ⟨tops,_,rfl⟩ := List.mem_map.mp found
  simp [rowsFromLower]

theorem floor_of_layout_check {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    {n m t k a b : Nat} (aPos : 0 < a) (atLeastTwo : 1 < Nat.card P) (size : m+t+k = n+1)
    {sources targets : List Rows}
    (checked : (layouts m t k).all (noBeatCheck n m k a sources targets) = true)
    (smallSources : FixedSmallCoverBank (a-1) sources) (targetFloor : TargetFloorBank 4 targets)
    (x : P) (point : IsWeakPoint x) (core : NoBeat P)
    (connected : ∀ y, (comparabilitySetoid P).r y x)
    (mins : (minima P).card = m) (mids : (middle P).card = t) (maxs : (maxima P).card = k)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) : 4 ≤ b := by
  classical
  letI : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp atLeastTwo
  have noIsolated := not_isolated_of_connected x connected
  obtain ⟨r, found, sorted, modeled⟩ :=
    covers_of_levels_sorted_minima core noIsolated mins mids maxs
  have valid := List.all_eq_true.mp checked r found
  rw [size] at modeled sorted
  obtain ⟨ord, ⟨e⟩⟩ := modeled
  have conn (i : CategoryOrder ord) : (comparabilitySetoid (CategoryOrder ord)).r i (e.symm x) := by
    let rel (x y : P) := x ≤ y ∨ y ≤ x
    have route : Relation.ReflTransGen rel (e i) x := connected (e i)
    have lifted : (comparabilitySetoid (CategoryOrder ord)).r (e.symm (e i)) (e.symm x) :=
      Relation.ReflTransGen.lift e.symm
        (fun _ _ h => h.imp (fun le => e.symm.monotone le) (fun le => e.symm.monotone le))
        (e i) x route
    simpa only [OrderIso.symm_apply_apply] using lifted
  have old := before.of_homeomorph (lowerSetHomeomorph e)
  have free := (noBeat_orderIso_iff e).mpr core
  have gate := coreValid ord aPos sorted (count_of_iso ord e maxs) free _ conn old
  simp only [noBeatCheck,gate,Bool.false_or,Bool.or_eq_true] at valid
  rcases valid with listed | good
  · have member := List.contains_iff_mem.mp listed
    exact (old.2 (a-1) (by omega) (smallSources ord ((length_of_layout found).trans size) member)).elim
  let mark := e.symm x
  have hx : e mark = x := e.apply_symm_apply x
  have weakLocal := (isWeakPoint_orderIso_iff e mark).mpr (hx.symm ▸ point)
  have notBeat : ¬ (UpBeat mark ∨ DownBeat mark) := fun h => h.elim (free mark).1 (free mark).2
  let targetIso : {y : CategoryOrder ord // y ≠ mark} ≃o {y : P // y ≠ x} :=
    ⟨e.toEquiv.subtypeEquiv (fun y => not_congr (by
      change (y = mark) ↔ (e y = x)
      rw [← hx, e.injective.eq_iff])), e.map_rel_iff'⟩
  exact floor_of_marked_cover_check ord good targetFloor mark weakLocal notBeat
    (after.of_homeomorph (lowerSetHomeomorph targetIso))

/-- The cover gate is sound for the normalized representative of every
connected beat-free source with the specified level sizes. -/
theorem floor_of_covered_prefix_check {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    {n m t k a b : Nat} (aPos : 0 < a) (atLeastTwo : 1 < Nat.card P) (size : m+t+k = n+1)
    {sources targets : List Rows}
    (checked : (prefixes m t).toArray.all (prefixCheckCovered n m k a sources targets) = true)
    (smallSources : FixedSmallCoverBank (a-1) sources) (targetFloor : TargetFloorBank 4 targets)
    (x : P) (point : IsWeakPoint x) (core : NoBeat P)
    (connected : ∀ y, (comparabilitySetoid P).r y x)
    (mins : (minima P).card = m) (mids : (middle P).card = t) (maxs : (maxima P).card = k)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) : 4 ≤ b := by
  classical
  letI : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp atLeastTwo
  have noIsolated := not_isolated_of_connected x connected
  obtain ⟨r, found, sorted, modeled⟩ :=
    covers_of_levels_sorted_minima core noIsolated mins mids maxs
  obtain ⟨base, baseListed, fromBase⟩ := List.mem_flatMap.mp found
  obtain ⟨top, topListed, rfl⟩ := List.mem_map.mp fromBase
  rw [size] at modeled sorted
  obtain ⟨ord, ⟨e⟩⟩ := modeled
  have conn (i : CategoryOrder ord) : (comparabilitySetoid (CategoryOrder ord)).r i (e.symm x) := by
    let rel (x y : P) := x ≤ y ∨ y ≤ x
    have route : Relation.ReflTransGen rel (e i) x := connected (e i)
    have lifted : (comparabilitySetoid (CategoryOrder ord)).r (e.symm (e i)) (e.symm x) :=
      Relation.ReflTransGen.lift e.symm
        (fun _ _ h => h.imp (fun le => e.symm.monotone le) (fun le => e.symm.monotone le))
        (e i) x route
    simpa only [OrderIso.symm_apply_apply] using lifted
  have old := before.of_homeomorph (lowerSetHomeomorph e)
  have free := (noBeat_orderIso_iff e).mpr core
  have maxCountNew := count_of_iso ord e maxs
  have gate := coreValid ord aPos sorted maxCountNew free _ conn old
  have checks : (prefixes m t).all (prefixCheckCovered n m k a sources targets) = true := by
    simpa using checked
  have valid := prefixCheckCovered_sound size baseListed topListed ord maxCountNew free
    (List.all_eq_true.mp checks base baseListed)
  simp only [noBeatCheck, gate, Bool.false_or, Bool.or_eq_true] at valid
  rcases valid with listed | good
  · have member := List.contains_iff_mem.mp listed
    exact (old.2 (a-1) (by omega) (smallSources ord (by simp [rowsFromLower]) member)).elim
  let mark := e.symm x
  have hx : e mark = x := e.apply_symm_apply x
  have weakLocal := (isWeakPoint_orderIso_iff e mark).mpr (hx.symm ▸ point)
  have notBeat : ¬ (UpBeat mark ∨ DownBeat mark) := fun h => h.elim (free mark).1 (free mark).2
  let targetIso : {y : CategoryOrder ord // y ≠ mark} ≃o {y : P // y ≠ x} :=
    ⟨e.toEquiv.subtypeEquiv (fun y => not_congr (by
      change (y = mark) ↔ (e y = x)
      rw [← hx, e.injective.eq_iff])), e.map_rel_iff'⟩
  exact floor_of_marked_cover_check ord good targetFloor mark weakLocal notBeat
    (after.of_homeomorph (lowerSetHomeomorph targetIso))


#print axioms floor_of_layout_check
#print axioms floor_of_covered_prefix_check

end FiniteTopology.R490FloorChecks
