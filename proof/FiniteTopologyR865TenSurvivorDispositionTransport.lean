module

public import FiniteTopologyR865ActualFirstCoverRiseThroughEleven

@[expose] public section

namespace FiniteTopology.R865TenTargetReplay

open Topology

universe u

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    Fintype (CategoryOrder order) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    DecidableEq (CategoryOrder order) :=
  inferInstanceAs (DecidableEq (Fin n))

theorem excludesSurvivorRow_of_profile_absence {r : Rows}
    (absent : ∀ (order : StrictOrder 10 r) {b : Nat}, 3 ≤ b →
      OrderCategoryDepthAt (CategoryOrder order) 2 2 b 2 → False) :
    ExcludesSurvivorRow.{u} r := by
  intro P _ _ _ x _ _ b floor after t path order labels
  exact absent order floor ((path.survivor_orderCategoryDepthAt after).of_orderIso labels)

theorem excludesSurvivorRow_of_original_first_cover {r : Rows}
    (first : ∀ order : StrictOrder 10 r,
      HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2) :
    ExcludesSurvivorRow.{u} r := by
  apply excludesSurvivorRow_of_profile_absence
  intro order b _ after
  obtain ⟨_, _, stable, depth⟩ := after
  have early := (leastStableSubdivisionDepth_le_iff stable 1).mpr ⟨first order, stable.2 1⟩
  rw [depth] at early
  omega

#print axioms excludesSurvivorRow_of_profile_absence
#print axioms excludesSurvivorRow_of_original_first_cover

end FiniteTopology.R865TenTargetReplay
