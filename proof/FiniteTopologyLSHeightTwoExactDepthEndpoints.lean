module

public import FiniteTopologyLSHeightTwoSubdivisionDensityReflection
public import FiniteTopologyLSMarkedOutsiderAntichainDepth
public import FiniteTopologyLSMarkedThirteenOneSideGenericPositive
import all FiniteTopologyLSMarkedOutsiderAntichainDepth
import all FiniteTopologyLSMarkedThirteenOneSideFiveSixPositive
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath
open private joined_lower_of_order_connected from FiniteTopologyLSMarkedOutsiderAntichainDepth
open private categoryTwo from FiniteTopologyLSMarkedThirteenOneSideFiveSixPositive

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    DecidableEq (CategoryOrder order) := inferInstanceAs (DecidableEq (Fin n))

/-- The second subdivision of any connected height-two finite poset admits
a two-open categorical cover, using the minimum and maximum antichains. -/
theorem height_two_second_cover {P : Type*} [PartialOrder P] [Finite P]
    (base : P) (connected : orderComponentCount P = 1)
    (noThree : ∀ a b c : P, a < b → b < c → False) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 2)) 2 := by
  let A : Set P := {x | IsMin x}
  let B : Set P := {x | IsMax x}
  apply subdivision_two_has_categorical_cover_of_colours A B base base
  · intro x
    by_cases low : IsMin x
    · exact Or.inl low
    · refine Or.inr ?_
      change IsMax x
      by_contra high
      obtain ⟨a,ax⟩ := not_isMin_iff.mp low
      obtain ⟨b,xb⟩ := not_isMax_iff.mp high
      exact noThree a x b ax xb
  · apply lowerSet_subtype_nullhomotopic_of_antichain
    · intro x y lesser
      exact Subtype.ext (le_antisymm lesser (y.property lesser))
    · intro x
      exact joined_lower_of_order_connected (p := base) connected x.val
  · apply lowerSet_subtype_nullhomotopic_of_antichain
    · intro x y lesser
      exact Subtype.ext (le_antisymm lesser (x.property lesser))
    · intro x
      exact joined_lower_of_order_connected (p := base) connected x.val

theorem actualDepthTwo_of_height_two_density {n k : Nat} {r : Rows}
    (order : StrictOrder n r) (positive : 0 < n)
    (noThree : ∀ a b c : Fin n, strict r a b = true → strict r b c = true → False)
    (connected : rowConnectivityCheck n r = true)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder order)) k) (large : 2 < k)
    {faces : Faces} {support : Nat}
    (known : faces = firstSubdivisionFaces n r)
    (dense : checkGraphSubdivisionDensity n support faces = true)
    {obstruction : Option HomologyObstruction} (homology : obstructionCheck n r obstruction = true) :
    OrderCategoryDepthAt (CategoryOrder order) 2 2 k 2 := by
  classical
  let P := CategoryOrder order
  let base : P := ⟨0,positive⟩
  let _ : Nonempty P := ⟨base⟩
  have nonContractible := not_contractible_of_ordinary_category_gt_one (by omega) ordinary
  have second := height_two_second_cover base
    ((rowConnectivityCheck_iff_orderComponentCount_one order).mp connected) noThree
  have weak := categoryTwo second.orderRealization_of_iteratedSubdivision
    (obstructionCheck_sound order positive homology)
  have stable := hasStableCategory_two_of_cover P nonContractible second
  have upper : Nat.find stable.1 ≤ 2 := Nat.find_min' stable.1 ⟨second,stable.2 2⟩
  have noZero : Nat.find stable.1 ≠ 0 := by
    intro zero
    have attained := Nat.find_spec stable.1
    rw [zero] at attained
    exact ordinary.2 2 large attained.1
  have noOne : Nat.find stable.1 ≠ 1 := by
    intro one
    have attained := Nat.find_spec stable.1
    rw [one] at attained
    exact checkGraphSubdivisionDensity_sound order known dense attained.1
  refine ⟨ordinary,weak,stable,?_⟩
  change Nat.find stable.1 = 2
  omega

theorem actualDepthOne_of_checked_first_categorical_cover {n k : Nat} {r : Rows}
    (order : StrictOrder n r) (positive : 0 < n)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder order)) k) (large : 2 < k)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2)
    {obstruction : Option HomologyObstruction} (homology : obstructionCheck n r obstruction = true) :
    OrderCategoryDepthAt (CategoryOrder order) 2 2 k 1 := by
  classical
  let P := CategoryOrder order
  let _ : Nonempty P := ⟨⟨0,positive⟩⟩
  have weak := categoryTwo first.orderRealization_of_iteratedSubdivision
    (obstructionCheck_sound order positive homology)
  have stable := hasStableCategory_two_of_cover P
    (not_contractible_of_ordinary_category_gt_one (by omega) ordinary) first
  have upper : Nat.find stable.1 ≤ 1 := Nat.find_min' stable.1 ⟨first,stable.2 1⟩
  have noZero : Nat.find stable.1 ≠ 0 := by
    intro zero
    have attained := Nat.find_spec stable.1
    rw [zero] at attained
    exact ordinary.2 2 large attained.1
  refine ⟨ordinary,weak,stable,?_⟩
  change Nat.find stable.1 = 1
  omega

#print axioms height_two_second_cover
#print axioms actualDepthTwo_of_height_two_density
#print axioms actualDepthOne_of_checked_first_categorical_cover

end FiniteTopology.MarkedOrder.ThirteenOneSide
