module

public import FiniteTopologyR139M3T2DirectBranchFloor
public import FiniteTopologyModernMarkedProfile
public import FiniteTopologyLSRowConnectivityReflection
public import FiniteTopologyGreedyWeakCheck
public import FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.R139NoBeatM3T2

open Topology ObstructionStructure MarkedOrder R490FloorChecks WeakDeletionMaskedBeat

set_option linter.style.haveILetI false

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))
local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

def isBeatAt (r : Rows) (pin : Fin 13) : Bool :=
  maskedBeat (upperMasks 13 r) (lowerMasks 13 r) (fullMask 13) pin

def isWeakAt (r : Rows) (pin : Fin 13) : Bool :=
  maskedWeak (upperMasks 13 r) (lowerMasks 13 r) pin

/-- Fixed source and marked survivor donors address the unresolved portion of
a row. The other marks are checked by the direct branch lower bound. -/
def rosterRowCheck (knownSource : Bool) (knownTargets : List (Fin 13)) (r : Rows) : Bool :=
  knownSource || !rowConnectivityCheck 13 r || (List.finRange 13).any (isBeatAt r) ||
    (List.finRange 13).all (fun pin =>
      knownTargets.contains pin || !isWeakAt r pin || branchFloorCheck 12 4 (vertexDeletionRows r pin))

theorem row_floor_of_check {r : Rows} {knownSource : Bool} {knownTargets : List (Fin 13)}
    (checked : rosterRowCheck knownSource knownTargets r = true)
    (ord : StrictOrder 13 r) (pin : Fin 13) {b j : Nat}
    (actual : HasAtlasProfile (ofRows ord pin) 7 2 b j) (clean : NoBeat (CategoryOrder ord))
    (sourceDonor : knownSource = true → ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2)
    (targetDonor : pin ∈ knownTargets → 4 ≤ b) : 4 ≤ b := by
  classical
  letI : Fintype (ofRows ord pin).Point := inferInstanceAs (Fintype (Fin 13))
  letI : DecidableEq (ofRows ord pin).Point := inferInstanceAs (DecidableEq (Fin 13))
  have linked : rowConnectivityCheck 13 r = true :=
    (rowConnectivityCheck_iff_orderComponentCount_one ord).mpr actual.2.choose_spec.1
  have noBeatAt (p : Fin 13) : isBeatAt r p = false := by
    unfold isBeatAt
    rw [maskedBeat_eq, activePoints_fullMask]
    exact Bool.eq_false_iff.mpr (fun bp =>
      ((beatWithin_full_iff ord p).mp bp).elim (clean p).1 (clean p).2)
  have clear : (List.finRange 13).any (isBeatAt r) = false := by
    apply Bool.eq_false_iff.mpr
    intro present
    obtain ⟨p, _, beat⟩ := List.any_eq_true.mp present
    rw [noBeatAt p] at beat
    contradiction
  have weak : isWeakAt r pin = true :=
    (maskedWeak_iff ord pin).mpr
      ((greedyWeakCheck_iff ord List.nodup_range (fun _ => List.mem_range.mp) pin.val).mpr
        ((weakWithin_iff_isWeakPoint ord pin).mpr actual.2.choose_spec.2.holds.1))
  simp only [rosterRowCheck, linked, clear, Bool.not_true, Bool.or_false, Bool.or_eq_true] at checked
  rcases checked with sourcePassed | rest
  · exact (sourceDonor sourcePassed actual.2.choose_spec.2.holds.2.1).elim
  have mark := List.all_eq_true.mp rest pin (List.mem_finRange pin)
  simp only [weak, Bool.not_true, Bool.or_false, Bool.or_eq_true, List.contains_iff_mem] at mark
  rcases mark with targetPassed | direct
  · exact targetDonor targetPassed
  · exact direct_branch_floor ord pin direct actual.2.choose_spec.2.holds.2.2.1.1

#print axioms row_floor_of_check

end FiniteTopology.R139NoBeatM3T2
