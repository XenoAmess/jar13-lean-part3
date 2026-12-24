module

public import Batteries.Tactic.OpenPrivate
public import FiniteTopologySmallLSStableThreeProjectiveReduction
public import FiniteTopologySmallLSStable454
public import FiniteTopologyProjectivePlane13FigureOneStable
import all FiniteTopologySmallLSConnected

@[expose] public section

namespace FiniteTopology

open Topology ObstructionStructure
open private subsingleton_of_connected_isolated from FiniteTopologySmallLSConnected

universe u

private theorem stableCategory_three_of_projectivePlane_orderIso
    {P : Type u} [PartialOrder P] :
    (Nonempty (P ≃o CategoryOrder ProjectivePlane13.figureOneOrder) ∨
      Nonempty (P ≃o CategoryOrder ProjectivePlane13.strictOrder)) → HasStableCategory P 3 := by
  rintro (h | h)
  · obtain ⟨e⟩ := h
    exact ProjectivePlane13.figureOne_hasStableCategory_three.of_orderIso e
  · obtain ⟨e⟩ := h
    exact ProjectivePlane13.hasStableCategory_three.of_orderIso e

/-- A connected order on at most thirteen points lacks a two-cover at the
second subdivision exactly when it is one of the two projective-plane orders. -/
theorem not_secondSubdivision_hasCategoricalOpenCover_two_iff_projectivePlanes_of_connected_card_le_thirteen
    (P : Type u) [PartialOrder P] [Fintype P] (size : Nat.card P ≤ 13) (base : P)
    (connected : ∀ x, Relation.ReflTransGen (fun a b : P => a ≤ b ∨ b ≤ a) x base) :
    (¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 2)) 2) ↔
      Nonempty (P ≃o CategoryOrder ProjectivePlane13.figureOneOrder) ∨
        Nonempty (P ≃o CategoryOrder ProjectivePlane13.strictOrder) := by
  constructor
  · intro noTwo
    rcases projectivePlane_or_balanced_profile_of_connected_no_second_two_cover_through_thirteen
      P size base connected noTwo with figureOne | figureTwo | ⟨hc, hb, ha⟩
    · exact Or.inl figureOne
    · exact Or.inr figureTwo
    · obtain ⟨exactSize, _⟩ := thirteen_point_core_of_connected_no_second_two_cover P size base connected noTwo
      obtain ⟨core, noPair, _⟩ :=
        profiles_of_connected_no_second_two_cover_through_thirteen P size base connected noTwo
      have noIso (x : P) (isolated : IsMin x ∧ IsMax x) : False := by
        have singleton := subsingleton_of_connected_isolated base connected isolated
        have cap := Fintype.card_le_one_iff_subsingleton.mpr singleton
        rw [← Nat.card_eq_fintype_card, exactSize] at cap
        omega
      exact False.elim (noTwo
        (DanisOgut.secondSubdivision_hasCategoricalOpenCover_two_of_four_five_four P base connected
          core noIso hc hb ha noPair))
  · intro form
    exact (stableCategory_three_of_projectivePlane_orderIso form).2 2 2 (by decide)

theorem secondSubdivision_hasCategoricalOpenCover_of_small_stable_of_connected_card_le_thirteen
    (P : Type u) [PartialOrder P] [Fintype P] (size : Nat.card P ≤ 13) (base : P)
    (paths : ∀ x, Relation.ReflTransGen (fun a b : P => a ≤ b ∨ b ≤ a) x base)
    {s : Nat} (categoryBound : s ≤ 2) (stable : HasStableCategory P s) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 2)) s := by
  letI : Nonempty P := ⟨base⟩
  obtain ⟨k, attained⟩ := stable.1
  have positive := attained.1.positive
  have possibilities : s = 1 ∨ s = 2 := by omega
  rcases possibilities with rfl | rfl
  · have contractible := (iteratedSubdivision_contractible_iff P k).mp
      (contractible_of_categoricalOpenCover_one attained.1)
    exact (ordinary_category_one_of_contractible
      ((iteratedSubdivision_contractible_iff P 2).mpr contractible)).1
  · by_contra noTwo
    have shape := (not_secondSubdivision_hasCategoricalOpenCover_two_iff_projectivePlanes_of_connected_card_le_thirteen P size base paths).mp noTwo
    exact (stableCategory_three_of_projectivePlane_orderIso shape).2 k 2 (by decide) attained.1

#print axioms not_secondSubdivision_hasCategoricalOpenCover_two_iff_projectivePlanes_of_connected_card_le_thirteen
#print axioms secondSubdivision_hasCategoricalOpenCover_of_small_stable_of_connected_card_le_thirteen

end FiniteTopology
