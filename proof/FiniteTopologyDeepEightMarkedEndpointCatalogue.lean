module

public import FiniteTopologyDeepEightPositiveExactAtlas
public import FiniteTopologyDeepEightPositiveDistinct
public import FiniteTopologyDeepEightTwoBeatExactExclusions
public import FiniteTopologyDeepEightRemainingCompleteExclusions

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open Topology MarkedOrder DeepEightPositive

set_option maxRecDepth 20000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

theorem remaining_excluded {rows : Rows}
    (known : DeepEightSourceCover.ExcludesDeepToShallow rows) (ord : StrictOrder 13 rows) :
    ¬ HasAtlasProfile (ofRows ord 12) 8 2 8 1 := by
  classical
  rintro ⟨_, _, _, endpoints⟩
  letI : Fintype (ofRows ord 12).Point := inferInstanceAs (Fintype (Fin 13))
  letI : DecidableEq (ofRows ord 12).Point := inferInstanceAs (DecidableEq (Fin 13))
  obtain ⟨_, ⟨_, _, before, sourceDepth⟩, ⟨_, _, after, targetDepth⟩⟩ := endpoints.holds
  have sourceNotFirst :
      ¬ HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision (CategoryOrder ord))) 2 := by
    intro first
    have firstCover : HasCategoricalOpenCover
        (WithLowerSet (IteratedSubdivision (ofRows ord 12).Point 1)) 2 := first
    have bound : Nat.find before.1 ≤ 1 := Nat.find_min' before.1 ⟨firstCover, before.2 1⟩
    change Nat.find before.1 = 2 at sourceDepth
    omega
  have targetFirst := Nat.find_spec after.1
  change Nat.find after.1 = 1 at targetDepth
  rw [targetDepth] at targetFirst
  exact known ord sourceNotFirst targetFirst.1

structure CheckedCase where
  rows : Rows
  realized : Bool
  checker : ∀ ord : StrictOrder 13 rows, HasAtlasProfile (ofRows ord 12) 8 2 8 1 ↔ realized = true

theorem iff_true {rows : Rows}
    (positive : ∀ ord : StrictOrder 13 rows, HasAtlasProfile (ofRows ord 12) 8 2 8 1)
    (ord : StrictOrder 13 rows) : HasAtlasProfile (ofRows ord 12) 8 2 8 1 ↔ true = true :=
  ⟨fun _ => rfl, fun _ => positive ord⟩

theorem iff_false {rows : Rows}
    (negative : ∀ ord : StrictOrder 13 rows, ¬ HasAtlasProfile (ofRows ord 12) 8 2 8 1)
    (ord : StrictOrder 13 rows) : HasAtlasProfile (ofRows ord 12) 8 2 8 1 ↔ false = true :=
  ⟨fun candidate => (negative ord candidate).elim, fun eq => (Bool.false_ne_true eq).elim⟩

def asNegative (row : {r : Rows // DeepEightSourceCover.ExcludesDeepToShallow r}) : CheckedCase :=
  ⟨row.val, false, iff_false (remaining_excluded row.property)⟩

def twoBeatCases : List CheckedCase := [
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate0.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate0.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate1.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate1.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate2.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate2.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate3.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate3.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate4.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate4.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate5.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate5.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate6.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate6.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate7.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate7.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate8.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate8.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate9.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate9.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate10.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate10.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate11.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate11.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate12.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate12.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate13.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate13.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate14.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate14.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate15.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate15.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate16.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate16.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate17.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate17.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate18.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate18.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate19.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate19.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate20.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate20.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate21.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate21.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate22.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate22.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate23.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate23.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate24.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate24.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate25.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate25.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate26.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate26.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate27.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate27.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate28.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate28.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate29.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate29.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate30.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate30.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate31.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate31.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate32.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate32.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate33.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate33.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate34.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate34.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate35.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate35.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate36.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate36.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate37.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate37.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate38.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate38.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate39.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate39.excluded⟩,
  ⟨Case40.rows, true, iff_true Case40.markedRealization⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate41.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate41.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate42.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate42.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate43.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate43.excluded⟩,
  ⟨Case44.rows, true, iff_true Case44.markedRealization⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate45.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate45.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate46.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate46.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate47.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate47.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate48.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate48.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate49.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate49.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate50.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate50.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate51.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate51.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate52.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate52.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate53.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate53.excluded⟩,
  ⟨Case54.rows, true, iff_true Case54.markedRealization⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate55.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate55.excluded⟩,
  ⟨MarkedOrder.DeepEightTwoBeat.Candidate56.rows, false, iff_false MarkedOrder.DeepEightTwoBeat.Candidate56.excluded⟩
]

/-- The verified candidate roster on the three sectors, with the mark at label 12. -/
def checkedCases : List CheckedCase :=
  twoBeatCases ++ (DeepEightSourceCover.verifiedExclusions12 ++
    DeepEightSourceCover.verifiedExclusions13).map asNegative

/-- Every listed row is definitively classified by an exact marked profile theorem. -/
theorem profile_iff_flag (entry : CheckedCase) (ord : StrictOrder 13 entry.rows) :
    HasAtlasProfile (ofRows ord 12) 8 2 8 1 ↔ entry.realized = true :=
  entry.checker ord

theorem checkedCases_count : checkedCases.length = 123 := by decide +kernel

theorem exactly_three_positive_rows :
    ((checkedCases.filter CheckedCase.realized).map CheckedCase.rows) =
      [Case40.rows, Case44.rows, Case54.rows] := by decide +kernel

#print axioms remaining_excluded
#print axioms profile_iff_flag
#print axioms checkedCases_count
#print axioms exactly_three_positive_rows

end FiniteTopology.DeepEightCatalogue
