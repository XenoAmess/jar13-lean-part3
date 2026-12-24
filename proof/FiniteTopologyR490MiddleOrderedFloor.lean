module

public import FiniteTopologyR490FloorActualSurvivor
public import FiniteTopologyR490MiddleSupportOrderedLayouts

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open ObstructionStructure Topology WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem floor_of_ordered_middle_prefix_checks {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    {n m t k a b : Nat} (aPos : 0 < a) (atLeastTwo : 1 < Nat.card P) (size : m+t+k = n+1)
    {sources targets : List Rows}
    (checked : ∀ base ∈ prefixes m t,
      MiddleSupportsSorted m base → prefixCheckCovered n m k a sources targets base = true)
    (smallSources : FixedSmallCoverBank (a-1) sources) (targetFloor : TargetFloorBank 4 targets)
    (x : P) (point : IsWeakPoint x) (core : NoBeat P)
    (connected : ∀ y, (comparabilitySetoid P).r y x)
    (mins : (minima P).card = m) (mids : (middle P).card = t) (maxs : (maxima P).card = k)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) : 4 ≤ b := by
  classical
  letI : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp atLeastTwo
  have noIsolated := not_isolated_of_connected x connected
  obtain ⟨base, baseListed, supportsOrdered, top, topListed, sorted, modeled⟩ :=
    covers_of_levels_ordered_middle_support core noIsolated mins mids maxs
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
  have valid := prefixCheckCovered_sound size baseListed topListed ord maxCountNew free
    (checked base baseListed supportsOrdered)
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

#print axioms floor_of_ordered_middle_prefix_checks

end FiniteTopology.R490FloorChecks
