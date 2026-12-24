module

public import FiniteTopologyMarkedAtlasPredecessor
public import FiniteTopologyLSWeakDeletionTwoMiddleSharpBound

@[expose] public section

namespace FiniteTopology.R139OneBeat

open Topology ObstructionStructure MarkedOrder

set_option linter.style.haveILetI false

/-- A marked-compatible fold to a beat-free twelve-point core forces
ordinary category at least six for the actual weak-deletion survivor. -/
theorem target_floor_of_compatible_fold (M : MarkedOrder.{0}) {b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M 7 2 b j)
    {v d : M.Point} (away : v ≠ M.mark) (other : d ≠ M.mark)
    (fold : BeatDominatedBy v d) (core : NoBeat {p : M.Point // p ≠ v}) :
    6 ≤ b := by
  classical
  letI : Finite M.Point := actual.2.choose
  let N := erase M v away.symm
  obtain ⟨card, inherited⟩ := atlas_profile_predecessor_of_beat (n := 12)
    M size actual away other fold
  have profile : HasAtlasProfile N 7 2 b j := inherited
  letI : Finite N.Point := profile.2.choose
  letI : Fintype N.Point := Fintype.ofFinite _
  have coreCard : Nat.card N.Point = 12 := card
  letI : Nontrivial N.Point :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [coreCard]; decide)
  have linked := (orderComponentCount_eq_one_iff_connected N.mark).mp profile.2.choose_spec.1
  obtain ⟨weak, before, after⟩ := profile.2.choose_spec.2.holds
  have bound : 7 ≤ b + 1 := ordinary_le_target_succ_of_noBeat_weak_add_five
    (show NoBeat N.Point from core) linked (by decide)
    (show Nat.card N.Point ≤ 7 + 5 from coreCard.le) before.1 weak after.1.1
  omega

#print axioms target_floor_of_compatible_fold

end FiniteTopology.R139OneBeat
