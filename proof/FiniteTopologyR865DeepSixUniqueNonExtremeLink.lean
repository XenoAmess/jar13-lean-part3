module

public import FiniteTopologyR865DeepSixRepeatedMiddleSquareObstruction

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold

open Topology RepeatedMiddle

/-- In a contractible finite-order space, the only point allowed to be
nonminimal is above every other point. -/
theorem all_below_unique_possible_nonminimum {Q : Type*} [PartialOrder Q]
    (contractible : ContractibleSpace (WithUpperSet Q)) (center : Q)
    (only : ∀ point, point≠center → IsMin point) :
    ∀ point, point≤center := by
  intro point
  by_contra missing
  have different : point≠center := fun eq => missing eq.le
  have minimal := only point different
  have isolated (q : Q) (related : q≤point ∨ point≤q) : q=point := by
    rcases related with below | above
    · exact below.antisymm (minimal below)
    · rcases lt_or_eq_of_le above with strict | equal
      · by_cases atCenter : q=center
        · exact (missing (atCenter ▸ above)).elim
        · exact (strict.not_ge (only q atCenter above)).elim
      · exact equal.symm
  exact different (eq_of_isolated_in_contractible_upper contractible point isolated center).symm

/-- In a contractible finite-order space, the only point allowed to be
nonmaximal lies below every other point. -/
theorem all_above_unique_possible_nonmaximum {Q : Type*} [PartialOrder Q]
    (contractible : ContractibleSpace (WithUpperSet Q)) (center : Q)
    (only : ∀ point, point≠center → IsMax point) :
    ∀ point, center≤point := by
  intro point
  by_contra missing
  have different : point≠center := fun eq => missing eq.ge
  have maximal := only point different
  have isolated (q : Q) (related : q≤point ∨ point≤q) : q=point := by
    rcases related with below | above
    · rcases lt_or_eq_of_le below with strict | equal
      · by_cases atCenter : q=center
        · exact (missing (atCenter ▸ below)).elim
        · exact (strict.not_ge (only q atCenter below)).elim
      · exact equal
    · exact (maximal above).antisymm above
  exact different (eq_of_isolated_in_contractible_upper contractible point isolated center).symm

#print axioms all_below_unique_possible_nonminimum
#print axioms all_above_unique_possible_nonmaximum

end FiniteTopology.R865DeepSixThreshold