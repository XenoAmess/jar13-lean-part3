module

public import FiniteTopologyR865DeepSixRepeatedMiddleCoverIncidenceBound
public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumUpperIncidences

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology
open scoped BigOperators

/-- Count strict incidences from their lower endpoint. -/
theorem incidence_count_from_lower {P : Type*} [PartialOrder P] [DecidableEq P] [DecidableLT P]
    (lower upper : Finset P) :
    ((lower.product upper).filter fun e => e.1 < e.2).card =
      ∑ x ∈ lower, (upper.filter fun y => x < y).card := by
  classical
  let fiber (x : P) := (upper.filter fun y => x < y).map
    (⟨fun y => (x,y),fun _ _ equal => congrArg Prod.snd equal⟩ : P ↪ P × P)
  have disjoint : (lower : Set P).PairwiseDisjoint fiber := by
    intro i _ j _ different
    apply Finset.disjoint_left.mpr
    intro e atI atJ
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp atI
    obtain ⟨z,_,equal⟩ := Finset.mem_map.mp atJ
    exact different (congrArg Prod.fst equal).symm
  have union : lower.biUnion fiber = (lower.product upper).filter (fun e => e.1 < e.2) := by
    ext e
    constructor
    · intro included
      obtain ⟨x,inLower,hit⟩ := Finset.mem_biUnion.mp included
      obtain ⟨y,inUpper,rfl⟩ := Finset.mem_map.mp hit
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨inLower,(Finset.mem_filter.mp inUpper).1⟩,(Finset.mem_filter.mp inUpper).2⟩
    · intro included
      obtain ⟨inProduct,edge⟩ := Finset.mem_filter.mp included
      obtain ⟨inLower,inUpper⟩ := Finset.mem_product.mp inProduct
      exact Finset.mem_biUnion.mpr
        ⟨e.1,inLower,Finset.mem_map.mpr ⟨e.2,Finset.mem_filter.mpr ⟨inUpper,edge⟩,rfl⟩⟩
  rw [← union,Finset.card_biUnion disjoint]
  simp only [fiber,Finset.card_map]

/-- A three-row subfamily of degree at least two limits the fourth row of
an incidence forest with at most six upper vertices to three neighbours. -/
theorem at_most_three_neighbours_of_fourth {P : Type*} [PartialOrder P] [Finite P]
    [DecidableEq P] [DecidableLT P] (height : HeightLEOne P)
    (contractible : ContractibleSpace (WithUpperSet P))
    (lower upper : Finset P) (three : lower.card=3) (atMostSix : upper.card≤6)
    {special : P} (new : special ∉ lower) (offUpper : special ∉ upper)
    (apart : Disjoint lower upper)
    (each : ∀ q ∈ lower, 2 ≤ (upper.filter fun p => q<p).card) :
    (upper.filter fun p => special<p).card ≤ 3 := by
  classical
  let L := insert special lower
  have disjoint : Disjoint L upper := by
    refine Finset.disjoint_left.mpr ?_
    intro q atL atU
    rcases Finset.mem_insert.mp atL with rfl | hit
    · exact offUpper atU
    · exact Finset.disjoint_left.mp apart hit atU
  have cardinal : L.card = 4 := by simp [L,new,three]
  have eachTotal := Finset.sum_le_sum (s := lower) each
  simp only [Finset.sum_const,smul_eq_mul,three] at eachTotal
  have smaller := categorical_incidence_count_lt height
    (FourMinimumLayout.categorical_universe_of_contractible
      ((contractible_upperSet_iff_lowerSet P).mp contractible))
    L upper ⟨special,Finset.mem_insert_self _ _⟩ disjoint (by simp)
  rw [Finset.card_union_of_disjoint disjoint,cardinal,incidence_count_from_lower] at smaller
  change (∑ x ∈ insert special lower, (upper.filter fun y => x<y).card) < _ at smaller
  rw [Finset.sum_insert new] at smaller
  omega

#print axioms at_most_three_neighbours_of_fourth

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
