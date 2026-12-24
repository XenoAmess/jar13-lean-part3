module

public import FiniteTopologyR865OriginalElevenRoofFirstCoverTransport
public import FiniteTopologyR865OriginalElevenMixedSurvivorTransport
public import FiniteTopologyR865TallRoofPermutationRoute

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers

open Topology MaximalCensusReferee R865TallRoofPermutationRoute
universe u

inductive ModelDisposition (row : Rows) : Prop
  | firstCover (cover : ∀ order : StrictOrder 11 row,
      HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2)
  | mixedDenied (denial : ∀ order : StrictOrder 11 row,
      ¬ HasFirstMixedCocycleColouring (CategoryOrder order))

structure KnownRoute where
  route : Nat × TallRoofRelabeling
  permutation : permutationCheck 11 route.2 = true
  disposition : ModelDisposition route.2.model

/-- Compose a checked original permutation with the matched actual survivor.
Both first covers and mixed denials transport across either row orientation. -/
theorem KnownRoute.excludes {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] {x : P} (known : KnownRoute)
    (weak : IsWeakPoint x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    (order : StrictOrder 11 known.route.2.observed) (labels : CategoryOrder order ≃o t) : False := by
  have matched := TallRoofRelabeling.matches_trans
    (permutationCheck_sound known.route.2 known.permutation order) labels
  rcases known.disposition with ⟨cover⟩ | ⟨deny⟩
  · have checked : FirstCoverRows [known.route.2.model] := by
      intro row listed order
      have same := List.mem_singleton.mp listed
      subst row
      exact cover order
    exact missing (first_cover_of_matched_actual_survivor path checked (List.mem_cons_self) matched)
  · exact excludes_matched_mixed_survivor weak first path matched deny

/-- An actual source reaching any one of the covered raw rows is excluded. -/
theorem excludes_at_known_raw_row {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] {x : P}
    (weak : IsWeakPoint x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {cases : List KnownRoute} {row : Rows}
    (listed : row ∈ cases.map (fun entry => entry.route.2.observed))
    (order : StrictOrder 11 row) (labels : CategoryOrder order ≃o t) : False := by
  obtain ⟨known, _, rfl⟩ := List.mem_map.mp listed
  exact known.excludes weak first missing path order labels

#print axioms KnownRoute.excludes
#print axioms excludes_at_known_raw_row

end FiniteTopology.R865OriginalElevenRoofCovers
