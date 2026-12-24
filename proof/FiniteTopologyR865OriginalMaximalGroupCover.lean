module

public import FiniteTopologyR865OriginalThreeMinimaCoreSupport
public meta import Batteries.Tactic.OpenPrivate
import all FiniteTopologyR865OriginalThreeMinimaCoreSupport
import all FiniteTopologyStructure

@[expose] public section

/-! Grouped principal opens give covers indexed by the retained maximal vertices. -/

namespace FiniteTopology
open Set Topology
open private categorical_lower_subtype_of_contractible from FiniteTopologyR865OriginalThreeMinimaCoreSupport
open private exists_maximal_above from FiniteTopologyStructure

universe u

theorem hasCategoricalOpenCover_of_maximal_groups {P : Type u} [PartialOrder P] [Finite P]
    {k : Nat} (group : Fin k → Set P) (lower : ∀ j, IsLowerSet (group j))
    (contractible : ∀ j, ContractibleSpace (WithLowerSet (group j)))
    (covered : ∀ q : P, IsMax q → ∃ j, q ∈ group j) :
    HasCategoricalOpenCover (WithLowerSet P) k := by
  refine ⟨fun j => {p | p.ofLowerSet ∈ group j}, ?_, ?_⟩
  · intro j
    exact categorical_lower_subtype_of_contractible (group j) (lower j) (contractible j)
  · intro x
    obtain ⟨q, xq, maximal⟩ := exists_maximal_above x.ofLowerSet
    obtain ⟨j, member⟩ := covered q maximal
    exact ⟨j, lower j xq member⟩

theorem hasCategoricalOpenCover_of_principal_groups
    {P : Type u} [PartialOrder P] [Finite P] {k : Nat}
    (group : Fin k → Set P)
    (contractible : ∀ j, ContractibleSpace
      (WithLowerSet {p : P // ∃ q ∈ group j, p ≤ q}))
    (covered : ∀ q : P, IsMax q → ∃ j, q ∈ group j) :
    HasCategoricalOpenCover (WithLowerSet P) k := by
  refine hasCategoricalOpenCover_of_maximal_groups
    (fun j => {p | ∃ q ∈ group j, p ≤ q}) ?_ contractible ?_
  · rintro j x y xy ⟨q, member, yq⟩
    exact ⟨q, member, xy.trans yq⟩
  · intro q maximal
    obtain ⟨j, member⟩ := covered q maximal
    exact ⟨j, q, member, le_rfl⟩

#print axioms hasCategoricalOpenCover_of_maximal_groups
#print axioms hasCategoricalOpenCover_of_principal_groups
end FiniteTopology
