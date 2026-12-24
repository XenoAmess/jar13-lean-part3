module

public import FiniteTopologyR865OriginalOneBeatOneMiddleFloor
public import FiniteTopologyLSCommutingBeatDeletion

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology ObstructionStructure

/-- For a two-middle beat complement, commuting the marked deletion past
a differently dominated beat would give a forbidden two-chart survivor. -/
theorem mark_eq_dominator_of_one_beat_core_with_two_middles
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {x v w : P}
    (attached : BeatDominatedBy v w) (different : x ≠ v)
    (geometry : letI : Fintype {y : P // y ≠ v} := Fintype.ofFinite _
      (middle {y : P // y ≠ v}).card ≤ 2 ∧ (maxima {y : P // y ≠ v}).card ≤ 8)
    (point : IsWeakPoint x) (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) 2) :
    w = x := by
  classical
  by_contra apart
  let Q := {y : P // y ≠ v}
  letI : Fintype Q := Fintype.ofFinite _
  let mark : Q := ⟨x,different⟩
  obtain ⟨localWeak,⟨beforeFold⟩,⟨afterFold⟩⟩ := attached.commute_weakDeletion apart different point
  have localOrdinary := before.of_homotopyEquiv beforeFold.symm
  have localCover := after.of_homotopyEquiv afterFold.symm
  have notBeat : ¬ (UpBeat mark ∨ DownBeat mark) := by
    intro beat
    obtain ⟨e⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 0
    exact localOrdinary.2 2 (by decide) (localCover.of_homotopyEquiv e)
  exact no_two_cover_of_at_most_two_middle geometry.1 geometry.2 localWeak notBeat localOrdinary localCover

#print axioms mark_eq_dominator_of_one_beat_core_with_two_middles

end FiniteTopology.WeakTwoThirteenSevenTwoModern
