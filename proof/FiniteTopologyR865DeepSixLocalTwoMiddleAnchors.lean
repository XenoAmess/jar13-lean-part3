module

public import FiniteTopologyR139MinimalTwoMiddleCategoryFloorShared
public import FiniteTopologyR865DeepSixThreeLevelWeakMinimaEncoded

@[expose] public section

namespace FiniteTopology.R139TwoMiddle

open Topology ObstructionStructure Set

variable {P : Type*} [PartialOrder P] [Fintype P] {x left right : P}

/-- Every pair of maximal anchors avoiding the same side of a minimal mark
still obstructs a common categorical chart after the mark is erased. -/
theorem cover_bound_of_anchors_avoiding_one_side (minimal : IsMin x)
    (leftAbove : x < left) (covered : ∀ q, x < q → left ≤ q ∨ right ≤ q)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) (maxima P).card)
    {k b : Nat} (anchors : Fin k ↪ P)
    (maximal : ∀ i, IsMax (anchors i)) (outside : ∀ i, ¬ right ≤ anchors i)
    (after : HasCategoricalOpenCover (WithLowerSet {q : P // q ≠ x}) b) : k ≤ b := by
  classical
  let Q := {q : P // q ≠ x}
  have away (i : Fin k) : anchors i ≠ x := fun eq => (maximal i).not_lt (eq.symm ▸ leftAbove)
  obtain ⟨charts,cat,covers⟩ := after
  choose colour used using fun i : Fin k => covers (WithLowerSet.toLowerSet (⟨anchors i,away i⟩ : Q))
  have distinct : Function.Injective colour := by
    intro i j sameColour
    by_contra apart
    let a := anchors i
    let c := anchors j
    let chart := charts (colour i)
    have categorical : IsCategoricalOpen chart := cat _
    have inA : WithLowerSet.toLowerSet (⟨a,away i⟩ : Q) ∈ chart := used i
    have inC : WithLowerSet.toLowerSet (⟨c,away j⟩ : Q) ∈ chart := by
      change WithLowerSet.toLowerSet (⟨c,away j⟩ : Q) ∈ charts (colour i)
      rw [sameColour]
      exact used j
    have fails := pair_open_not_categorical_of_tight_maxima ordinary (maximal i) (maximal j)
      (fun h => apart (anchors.injective h))
    have goLeft {q : P} (fresh : x < q) (side : ¬ right ≤ q) : left ≤ q :=
      (covered q fresh).resolve_right side
    by_cases hit : x < a ∨ x < c
    · have under : left ≤ a ∨ left ≤ c := hit.imp
        (fun h => goLeft h (outside i)) (fun h => goLeft h (outside j))
      have inLeft : WithLowerSet.toLowerSet (⟨left,leftAbove.ne'⟩ : Q) ∈ chart :=
        under.elim (fun h => (IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1) h inA)
          (fun h => (IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1) h inC)
      have least (q : P) (belongs : q ≤ a ∨ q ≤ c) (strict : x < q) : left ≤ q :=
        goLeft strict (fun bad => belongs.elim
          (fun le => outside i (bad.trans le)) (fun le => outside j (bad.trans le)))
      exact fails (one_point_fold_pair_open minimal leftAbove least categorical (away i) (away j) inA inC inLeft)
    · have only (q : P) (belongs : q ≤ a ∨ q ≤ c) (above : x ≤ q) : q ≤ a :=
        belongs.elim id (fun toC => (hit (Or.inr (lt_of_le_of_ne (above.trans toC) (away j).symm))).elim)
      exact fails (cone_fold_pair_open (away i) only categorical (away i) (away j) inA inC inA)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective colour distinct

#print axioms cover_bound_of_anchors_avoiding_one_side

end FiniteTopology.R139TwoMiddle

namespace FiniteTopology.R865DeepSixThreshold.ThreeLevelOrder

open Topology ObstructionStructure R139TwoMiddle

variable {P : Type*} [PartialOrder P] [Fintype P] {m t h : Nat}

theorem anchor_floor_at_two_supported_middles (g : ThreeLevelOrder P m t h)
    (i : Fin m) (left right : Fin t)
    (leftAbove : g.low i < g.mid left)
    (only : ∀ j, g.low i < g.mid j → j=left ∨ j=right)
    (weak : IsWeakPoint (g.low i))
    (ordinary : HasOrdinaryCategory (WithLowerSet P) (maxima P).card)
    {k b : Nat} (anchors : Fin k ↪ Fin h)
    (outside : ∀ j, ¬ g.mid right < g.peak (anchors j))
    (after : HasCategoricalOpenCover (WithLowerSet {q : P // q ≠ g.low i}) b) : k≤b := by
  have aboveAny (q : P) (above : g.low i < q) : g.mid left ≤ q ∨ g.mid right ≤ q := by
    rcases g.above_minimum above with ⟨j,eq⟩ | ⟨a,eq⟩
    · rcases only j (eq ▸ above) with rfl | rfl
      · exact Or.inl eq.symm.le
      · exact Or.inr eq.symm.le
    · by_contra! no
      have denied := g.no_weak_minimum_of_isolated_peak leftAbove (eq ▸ above) (fun j edge toPeak => by
        rcases only j edge with rfl | rfl
        · exact no.1 (toPeak.le.trans eq.symm.le)
        · exact no.2 (toPeak.le.trans eq.symm.le))
      exact denied weak
  let peaks : Fin h ↪ P :=
    ⟨g.peak, fun _ _ eq => Sum.inr.inj (Sum.inr.inj (g.labels.injective eq))⟩
  apply cover_bound_of_anchors_avoiding_one_side (g.low_minimal i) leftAbove aboveAny ordinary
    (anchors.trans peaks) (fun j => g.high_maximal (anchors j)) ?_ after
  intro j le
  have apart : g.mid right ≠ g.peak (anchors j) :=
    fun eq => Sum.inl_ne_inr (Sum.inr.inj (g.labels.injective eq))
  exact outside j (lt_of_le_of_ne le apart)

#print axioms anchor_floor_at_two_supported_middles

end FiniteTopology.R865DeepSixThreshold.ThreeLevelOrder
