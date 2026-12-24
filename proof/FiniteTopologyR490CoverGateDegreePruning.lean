module

public import FiniteTopologyR490NoBeatDegreePruning
public import FiniteTopologyR490CoverGateUniform

@[expose] public section

namespace FiniteTopology.R490FloorChecks.CoverGate

/-- Preserve the original immediate-cover gate, adding the proved bound on
how much the remaining columns can change the ordering of minima. -/
def noBeatPruned (head n m k a : Nat) (sources targets : List Light.Rows) :
    Nat → List Nat → List (Nat × Nat) → CoverState → Bool
  | 0, selected, _, state =>
    !allCovered head state.twice ||
      Light.noBeatCheckFast n m k a sources targets (Light.rowsFromLowerFast (n+1) selected)
  | 1, selected, choices, state =>
    if minimaDegreeImpossible m 1 selected (choices.map Prod.fst) then true
    else if !allCovered head (state.once ||| state.twice) then true
    else choices.all fun last =>
      !allCovered head (state.add last.2).twice ||
        Light.noBeatCheckFast n m k a sources targets (Light.rowsFromLowerFast (n+1) (selected ++ [last.1]))
  | remaining+2, selected, choices, state =>
    if minimaDegreeImpossible m (remaining+2) selected (choices.map Prod.fst) then true
    else choices.all fun first =>
      noBeatPruned head n m k a sources targets (remaining+1) (selected ++ [first.1])
        (choices.filter (fun col => decide (first.1 ≤ col.1))) (state.add first.2)

private theorem allCoverTopsLast_of_impossible {head n m k a remaining : Nat}
    {sources targets : List Light.Rows} {selected : List Nat}
    {choices : List (Nat × Nat)} {state : CoverState}
    (minima : m ≤ n+1) (width : selected.length + remaining = n+1)
    (reject : minimaDegreeImpossible m remaining selected (choices.map Prod.fst) = true) :
    allCoverTopsLast head choices remaining state
      (fun rest => Light.noBeatCheckFast n m k a sources targets
        (Light.rowsFromLowerFast (n+1) (selected ++ rest))) = true := by
  apply allCoverTopsLast_of_uniform
  intro rest length allowed
  have total : (selected ++ rest).length = n+1 := by simp only [List.length_append, length, width]
  apply noBeatCheckFast_true_of_impossible minima total length _ reject
  intro col listed
  obtain ⟨entry, found, identifies⟩ := allowed col listed
  exact List.mem_map.mpr ⟨entry, found, identifies⟩

theorem allCoverTopsLast_of_noBeatPruned {head n m k a : Nat}
    {sources targets : List Light.Rows} (remaining : Nat)
    {selected : List Nat} {choices : List (Nat × Nat)} {state : CoverState}
    (minima : m ≤ n+1) (width : selected.length + remaining = n+1)
    (checked : noBeatPruned head n m k a sources targets remaining selected choices state = true) :
    allCoverTopsLast head choices remaining state
      (fun rest => Light.noBeatCheckFast n m k a sources targets
        (Light.rowsFromLowerFast (n+1) (selected ++ rest))) = true := by
  induction remaining generalizing selected choices state with
  | zero =>
      simpa only [noBeatPruned, allCoverTopsLast, List.append_nil] using checked
  | succ remaining ih =>
      by_cases rejected : minimaDegreeImpossible m (remaining+1) selected (choices.map Prod.fst) = true
      · exact allCoverTopsLast_of_impossible minima width rejected
      · cases remaining with
        | zero =>
            simpa only [noBeatPruned, allCoverTopsLast, rejected, Bool.false_eq_true, ite_false] using checked
        | succ rest =>
            have children :
                (choices.all fun first =>
                  noBeatPruned head n m k a sources targets (rest+1) (selected ++ [first.1])
                    (choices.filter (fun col => decide (first.1 ≤ col.1))) (state.add first.2)) = true :=
              by simpa only [noBeatPruned, rejected, Bool.false_eq_true, ite_false] using checked
            rw [allCoverTopsLast]
            apply List.all_eq_true.mpr
            intro first found
            have childWidth : (selected ++ [first.1]).length + (rest+1) = n+1 := by
              simp only [List.length_append, List.length_cons, List.length_nil] at *
              omega
            have child := ih childWidth (List.all_eq_true.mp children first found)
            simpa only [List.append_assoc, List.singleton_append] using child

#print axioms allCoverTopsLast_of_noBeatPruned

theorem originalAllCoverTopsSorted_of_noBeatPruned {head n m k a : Nat}
    {sources targets : List Light.Rows} (remaining : Nat)
    {selected : List Nat} {choices : List (Nat × Nat)} {state : CoverState}
    (minima : m ≤ n+1) (width : selected.length + remaining = n+1)
    (sorted : choices.Pairwise fun x y => x.1 < y.1)
    (checked : noBeatPruned head n m k a sources targets remaining selected choices state = true) :
    allCoverTopsSorted head choices remaining state
      (fun rest => noBeatCheckFast n m k a sources targets
        (rowsFromLowerFast (n+1) (selected ++ rest))) = true := by
  have evaluate :
      (fun rest => noBeatCheckFast n m k a sources targets
        (rowsFromLowerFast (n+1) (selected ++ rest))) =
        (fun rest => Light.noBeatCheckFast n m k a sources targets
          (Light.rowsFromLowerFast (n+1) (selected ++ rest))) := by
    funext rest
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, allCoverTopsSorted_eq _ _ _ _ _ sorted]
  exact allCoverTopsLast_of_noBeatPruned remaining minima width checked

#print axioms originalAllCoverTopsSorted_of_noBeatPruned

end FiniteTopology.R490FloorChecks.CoverGate
