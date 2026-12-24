module

public import FiniteTopologyR490CoverGateDegreePruning
import all FiniteTopologyR490ArchivedCoverGate
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open private nondecreasingFacts from FiniteTopologyR490ArchivedCoverGate

/-- Direct original no-beat checks with the same choice order and the proved
minimum-degree cutoff before expanding a suffix. -/
def noBeatDirectPruned (n m k a : Nat) (sources targets : List Light.Rows) :
    Nat → List Nat → List Nat → Bool
  | 0, selected, _ =>
      Light.noBeatCheckFast n m k a sources targets (Light.rowsFromLowerFast (n+1) selected)
  | remaining+1, selected, choices =>
      if minimaDegreeImpossible m (remaining+1) selected choices then true
      else choices.all fun first =>
        noBeatDirectPruned n m k a sources targets remaining (selected ++ [first])
          (choices.filter (fun col => decide (first ≤ col)))

theorem allNoBeatDirect_of_pruned {n m k a : Nat} {sources targets : List Light.Rows}
    (remaining : Nat) {selected choices : List Nat}
    (minima : m ≤ n+1) (width : selected.length + remaining = n+1)
    (checked : noBeatDirectPruned n m k a sources targets remaining selected choices = true) :
    (Light.listsNondecreasing choices remaining).all
      (fun rest => Light.noBeatCheckFast n m k a sources targets
        (Light.rowsFromLowerFast (n+1) (selected ++ rest))) = true := by
  induction remaining generalizing selected choices with
  | zero =>
      simpa only [noBeatDirectPruned, Light.listsNondecreasing, List.all_cons,
        List.all_nil, Bool.and_true, List.append_nil] using checked
  | succ remaining ih =>
      by_cases rejected : minimaDegreeImpossible m (remaining+1) selected choices = true
      · apply List.all_eq_true.mpr
        intro rest appears
        rw [lightTops_eq] at appears
        obtain ⟨length, available⟩ := nondecreasingFacts appears
        have total : (selected ++ rest).length = n+1 := by simp only [List.length_append, length, width]
        exact noBeatCheckFast_true_of_impossible minima total length available rejected
      · have children :
          (choices.all fun first => noBeatDirectPruned n m k a sources targets remaining
            (selected ++ [first]) (choices.filter (fun col => decide (first ≤ col)))) = true := by
          simpa only [noBeatDirectPruned, rejected, Bool.false_eq_true, ite_false] using checked
        apply List.all_eq_true.mpr
        intro rest appears
        rw [Light.listsNondecreasing] at appears
        obtain ⟨first, firstFound, finalFound⟩ := List.mem_flatMap.mp appears
        obtain ⟨tail, allowed, rfl⟩ := List.mem_map.mp finalFound
        have nextWidth : (selected ++ [first]).length + remaining = n+1 := by
          simp only [List.length_append, List.length_cons, List.length_nil] at *
          omega
        have next := ih nextWidth (List.all_eq_true.mp children first firstFound)
        have value := List.all_eq_true.mp next tail allowed
        simpa only [List.append_assoc, List.singleton_append] using value

#print axioms allNoBeatDirect_of_pruned

end FiniteTopology.R490FloorChecks
