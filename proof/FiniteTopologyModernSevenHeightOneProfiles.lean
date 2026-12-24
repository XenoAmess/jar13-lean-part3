module

public import FiniteTopologyModernTwelveSevenSamePositiveSupport
public import FiniteTopologyDeepEightDenseRetractSound
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option linter.style.haveILetI false

/-! Height-one endpoint certificates for the marked deep ordinary-seven catalogue. -/
namespace FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints

open Topology

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

def fenceTail (current : Rows) : List (List Nat × Nat) → List Rows
  | [] => []
  | (whereTo, destination) :: tail =>
    let next := current.mapIdx (fun i value => if whereTo.contains i then destination else value)
    next :: fenceTail next tail

def piece (n : Nat) (domain : List Nat) (moves : List (List Nat × Nat)) : CategoricalPiece :=
  ⟨domain, List.range n :: fenceTail (List.range n) moves⟩

/-- In a height-one order, a categorical open cannot contain the two upper vertices
of a four-cycle with two distinct common strict predecessors. -/
theorem separate_common_predecessors {P : Type*} [PartialOrder P] [Finite P]
    (height : HeightLEOne P) {U : Set (WithLowerSet P)} (categorical : IsCategoricalOpen U)
    {a b x y : P} (different : x ≠ y) (lowDifferent : a ≠ b)
    (ax : a < x) (ay : a < y) (bx : b < x) (by' : b < y)
    (hasX : WithLowerSet.toLowerSet x ∈ U) (hasY : WithLowerSet.toLowerSet y ∈ U) : False := by
  classical
  let weight (u v : P) : ZMod 2 := if u = a ∧ v = x then 1 else 0
  have diagonal (u : P) : weight u u = 0 := by
    by_cases isLow : u = a
    · subst u
      simp [weight, ax.ne]
    · simp [weight, isLow]
  let c : BinaryOneCocycle P :=
    ⟨weight, fun {p q r} pq qr => by
      rcases lt_or_eq_of_le pq with h | rfl
      · rcases lt_or_eq_of_le qr with k | rfl
        · exact (height h k).elim
        · rw [diagonal, add_zero]
      · rw [diagonal, zero_add]⟩
  obtain ⟨potential, exactOn⟩ := c.exact_on_categoricalOpen categorical
  have lower := IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1
  have ha : WithLowerSet.toLowerSet a ∈ U := lower ax.le hasX
  have hb : WithLowerSet.toLowerSet b ∈ U := lower bx.le hasX
  have p₁ : (1 : ZMod 2) = potential a + potential x := by
    simpa [c, weight] using exactOn ax.le ha hasX
  have p₂ : (0 : ZMod 2) = potential a + potential y := by
    simpa [c, weight, different.symm] using exactOn ay.le ha hasY
  have p₃ : (0 : ZMod 2) = potential b + potential x := by
    simpa [c, weight, lowDifferent.symm] using exactOn bx.le hb hasX
  have p₄ : (0 : ZMod 2) = potential b + potential y := by
    simpa [c, weight, lowDifferent.symm] using exactOn by'.le hb hasY
  have absurd : (1 : ZMod 2) = 0 := by linear_combination p₁ - p₂ - p₃ + p₄
  exact one_ne_zero absurd

/-- Pair-dependent common predecessors certify the lower bound for a categorical cover. -/
theorem ordinary_of_height_one_clique {n k : Nat} {r : Rows} (ord : StrictOrder n r)
    (tips : Fin k → Fin n) (injective : Function.Injective tips)
    (height : ∀ a b c : Fin n, strict r a b = true → strict r b c = true → False)
    (pairs : ∀ i j : Fin k, i ≠ j → ∃ a b : Fin n, a ≠ b ∧
      strict r a (tips i) = true ∧ strict r a (tips j) = true ∧
      strict r b (tips i) = true ∧ strict r b (tips j) = true)
    (upper : HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) k) :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) k := by
  classical
  refine ⟨upper, fun d small cover => ?_⟩
  obtain ⟨charts, categorical, covering⟩ := cover
  let tip (i : Fin k) : WithLowerSet (CategoryOrder ord) := WithLowerSet.toLowerSet (tips i)
  let chosen (i : Fin k) := Classical.choose (covering (tip i))
  have has (i : Fin k) : tip i ∈ charts (chosen i) := Classical.choose_spec (covering (tip i))
  have separating : Function.Injective chosen := by
    intro i j equal
    by_contra diff
    obtain ⟨a, b, ab, left, right, lowerLeft, lowerRight⟩ := pairs i j diff
    have height' : HeightLEOne (CategoryOrder ord) := fun {a b c} ab bc => height a b c ab bc
    exact separate_common_predecessors height' (categorical (chosen i))
      (fun same => diff (injective same)) ab left right lowerLeft lowerRight
      (has i) (equal.symm ▸ has j)
  have lowerBound := Fintype.card_le_of_injective chosen separating
  simp only [Fintype.card_fin] at lowerBound
  exact (Nat.not_le_of_lt small) lowerBound

/-- An ordinary cover, a first or second subdivision cover, and the Euler
obstruction certify the complete endpoint profile. -/
theorem profile_from_covers {n b d : Nat} {r : Rows} (ord : StrictOrder n r)
    (positive : 0 < n) (large : 2 < b) (dCases : d = 1 ∨ d = 2)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) b)
    (cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) d)) 2)
    (denies : d = 2 → ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2)
    (euler : orderEuler n r ≠ 1) : OrderCategoryDepthAt (CategoryOrder ord) 2 2 b d := by
  classical
  let Q := CategoryOrder ord
  letI : Nonempty Q := ⟨(⟨0, positive⟩ : Fin n)⟩
  have notWeaklyContractible : ¬ ContractibleSpace (OrderRealization Q) := by
    intro h
    have weak := weaklyContractible_of_orderRealization_contractible (P := Q) h
    exact euler (orderEuler_eq_one_of_binary_acyclic ord positive
      (binaryAcyclic_of_weakly_contractible ord weak.1 weak.2))
  have realized := cover.orderRealization_of_iteratedSubdivision
  have weakCategory : HasOrdinaryCategory (OrderRealization Q) 2 := by
    have two := hasCategoricalOpenCover_two_iff.mp realized
    obtain ⟨_, categorical, _⟩ := realized
    obtain ⟨p, _⟩ := (categorical 0).2
    exact HasOrdinaryCategoryTwo.hasOrdinaryCategory
      ⟨⟨p⟩, two, not_categorical_univ_of_not_contractible notWeaklyContractible⟩
  have stable := hasStableCategory_two_of_cover Q
    (not_contractible_of_ordinary_category_gt_one (by omega) ordinary) cover
  have upper : leastStableSubdivisionDepth stable ≤ d :=
    (leastStableSubdivisionDepth_le_iff stable d).mpr ⟨cover, stable.2 d⟩
  have neitherZero : leastStableSubdivisionDepth stable ≠ 0 := fun h =>
    (show b ≠ 2 by omega) ((leastStableSubdivisionDepth_eq_zero_iff stable ordinary).mp h)
  have neitherOne (isSecond : d = 2) : leastStableSubdivisionDepth stable ≠ 1 := by
    intro one
    have atDepth := Nat.find_spec stable.1
    have atOne : Nat.find stable.1 = 1 := one
    rw [atOne] at atDepth
    exact (denies isSecond) atDepth.1
  refine ⟨ordinary, weakCategory, stable, ?_⟩
  rcases dCases with one | two
  · omega
  · have excludesOne := neitherOne two
    omega

#print axioms separate_common_predecessors
#print axioms ordinary_of_height_one_clique
#print axioms profile_from_covers

end FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints