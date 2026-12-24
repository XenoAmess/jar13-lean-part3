module

public import FiniteTopologyR865OriginalElevenRoofFirstCoverTransport

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers

open Topology MaximalCensusReferee
universe u

/-- A first cover witnessed at each retained historical model address. -/
def FirstCoverBank (entries : List (Nat × Rows)) : Prop :=
  ∀ {index row}, (index, row) ∈ entries → ∀ order : StrictOrder 11 row,
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2

theorem FirstCoverBank.append {left right : List (Nat × Rows)}
    (firstLeft : FirstCoverBank left) (firstRight : FirstCoverBank right) :
    FirstCoverBank (left ++ right) := by
  intro index row listed order
  obtain source | source := List.mem_append.mp listed
  · exact firstLeft source order
  · exact firstRight source order

theorem FirstCoverBank.to_rows {entries : List (Nat × Rows)}
    (checked : FirstCoverBank entries) : FirstCoverRows (entries.map Prod.snd) := by
  intro row listed order
  obtain ⟨entry, present, equal⟩ := List.mem_map.mp listed
  rcases entry with ⟨index, encoded⟩
  change encoded = row at equal
  subst row
  exact checked present order

/-- An archived first cover on either orientation transports along the genuine
beat deletion path from the actual weak-delete target to its surviving core. -/
theorem first_cover_of_indexed_survivor {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    {entries : List (Nat × Rows)} (checked : FirstCoverBank entries)
    {index : Nat} {row : Rows} (listed : (index, row) ∈ entries)
    (matched : TallRoofRelabeling.matches (n := 11) row t) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2 := by
  have indexed : row ∈ entries.map Prod.snd :=
    List.mem_map.mpr ⟨(index, row), listed, rfl⟩
  exact first_cover_of_matched_actual_survivor path checked.to_rows indexed matched

#print axioms FirstCoverBank.append
#print axioms FirstCoverBank.to_rows
#print axioms first_cover_of_indexed_survivor

end FiniteTopology.R865OriginalElevenRoofCovers
