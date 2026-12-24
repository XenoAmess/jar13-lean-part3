module

public import FiniteTopologyR490NoBeatCoverLightIndex
public import FiniteTopologyR490NoBeatMixedArchivedPrefixes
import all FiniteTopologyR490NoBeatLightBridge
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R490FloorChecks.CoverGate

open private lightFullMask_eq from FiniteTopologyR490NoBeatLightBridge

private theorem coverComplete_eq (head mask : Nat) :
    Light.coverComplete head mask = allCovered head mask := by
  simp only [Light.coverComplete, allCovered, lightFullMask_eq]

theorem coverIndexedCheck_eq {source target : Light.RowBank}
    {sourceRows targetRows : List Light.Rows}
    (sourceEq : ∀ row, source.contains row = sourceRows.contains row)
    (targetEq : ∀ row, target.contains row = targetRows.contains row)
    (head n m k a remaining : Nat) (selected : List Nat) (choices : List (Nat × Nat))
    (state : CoverState) :
    Light.coverIndexedCheck head n m k a source target remaining selected choices state.once state.twice =
      noBeatFeasibilityPruned head n m k a sourceRows targetRows remaining selected choices state := by
  have sameDegree : Light.directDegreeImpossible = minimaDegreeImpossible := rfl
  have unavailable (choices : List (Nat × Nat)) (state : CoverState) :
      Light.coverUnavailable head choices state.twice = unreachableCoverBit head choices state := rfl
  induction remaining generalizing selected choices state with
  | zero =>
    simp only [Light.coverIndexedCheck, noBeatFeasibilityPruned, noBeatPruned, coverComplete_eq,
      Light.noBeatCheckWithIndices_eq sourceEq targetEq]
  | succ remaining ih =>
    cases remaining with
    | zero =>
      simp only [Light.coverIndexedCheck, noBeatFeasibilityPruned, noBeatPruned, coverComplete_eq,
        sameDegree, unavailable, CoverState.add, Light.noBeatCheckWithIndices_eq sourceEq targetEq]
    | succ remaining =>
      have indexed (first : Nat × Nat) :
          Light.coverIndexedCheck head n m k a source target (remaining+1) (selected ++ [first.1])
            (choices.filter (fun col => decide (first.1 ≤ col.1))) (state.once ||| first.2)
            (state.twice ||| (state.once &&& first.2)) =
          noBeatFeasibilityPruned head n m k a sourceRows targetRows (remaining+1) (selected ++ [first.1])
            (choices.filter (fun col => decide (first.1 ≤ col.1))) (state.add first.2) := by
        simpa only [CoverState.add] using
          ih (selected ++ [first.1]) (choices.filter (fun col => decide (first.1 ≤ col.1)))
            (state.add first.2)
      simp only [Light.coverIndexedCheck, noBeatFeasibilityPruned, sameDegree, unavailable, indexed]

#print axioms coverIndexedCheck_eq

end FiniteTopology.R490FloorChecks.CoverGate