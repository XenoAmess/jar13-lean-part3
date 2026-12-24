module

public import FiniteTopologyModernDeepSix13NoBeatTripleCover
import all FiniteTopologyR139MinimalTwoMiddleCategoryFloorShared
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R139TwoMiddle

open Topology ObstructionStructure ContinuousMap Set
open private R139TwoMiddle.common_is_max R139TwoMiddle.max_away R139TwoMiddle.swap_middle
  from FiniteTopologyR139MinimalTwoMiddleCategoryFloorShared

variable {P : Type*} [PartialOrder P] [Fintype P] {x : P}

/-- The common upper point of the two-middle link is maximal. -/
theorem shared_upper_is_maximal (L : TwoMiddleUpperLink x) : IsMax L.common :=
  common_is_max L

/-- All maxima survive deletion of the point below the link. -/
theorem maximal_survives_link_mark (L : TwoMiddleUpperLink x) {a : P} (aMax : IsMax a) : a ≠ x :=
  max_away L aMax

/-- Exchange the two incomparable middle points of the link. -/
def TwoMiddleUpperLink.swapSides (L : TwoMiddleUpperLink x) : TwoMiddleUpperLink x :=
  ⟨L.right,L.left,L.common,L.x_lt_right,L.x_lt_left,L.right_middle,L.left_middle,
   L.off_right,L.off_left,L.right_lt_common,L.left_lt_common,
   fun y mid => (L.middle_cases y mid).symm, fun y above => (L.covers y above).symm,
   fun y r l => L.common_unique y l r⟩

/-- If one branch tip and the shared upper maximum occur in the same target
chart, their common lower ideal is the principal ideal of that branch's middle. -/
theorem center_overlap_below_left (L : TwoMiddleUpperLink x)
    {a : P} (aMax : IsMax a) (apart : a ≠ L.common)
    (left : L.left < a) (notRight : ¬ L.right ≤ a)
    {C : Set (WithLowerSet {p : P // p ≠ x})} (cat : IsCategoricalOpen C)
    (aIn : WithLowerSet.toLowerSet (⟨a,maximal_survives_link_mark L aMax⟩ : {p : P // p ≠ x}) ∈ C)
    (centerIn : WithLowerSet.toLowerSet (⟨L.common,maximal_survives_link_mark L (shared_upper_is_maximal L)⟩ : {p : P // p ≠ x}) ∈ C) :
    ∀ r : P, r ≤ a → r ≤ L.common → r ≤ L.left := by
  intro r ra rc
  by_contra rl
  have rMin : IsMin r := by
    by_contra nonMin
    have rNonMax : ¬ IsMax r := by
      intro top
      have first := top.eq_of_le ra
      have second := top.eq_of_le rc
      exact apart (first.symm.trans second)
    rcases L.middle_cases r ⟨nonMin,rNonMax⟩ with atL | atR
    · exact rl atL.le
    · exact notRight (atR ▸ ra)
  have rStrict : r < a := lt_of_le_of_ne ra (fun equal => rMin.not_lt (equal.symm ▸ left))
  have retained : r ≠ x := fun equal => rl (equal.symm ▸ L.x_lt_left.le)
  have different : L.left ≠ r := fun eq => rl eq.ge
  have outsideInterval (z : P) (rz : r < z) (za : z < a) : False := by
    rcases L.middle_cases z ⟨fun min => min.not_lt rz,fun top => top.not_lt za⟩ with atL | atR
    · exact rl (atL ▸ rz.le)
    · exact notRight (atR ▸ za.le)
  let Q := {p : P // p ≠ x}
  let rr : Q := ⟨r,retained⟩
  let ll : Q := ⟨L.left,L.x_lt_left.ne'⟩
  let aa : Q := ⟨a,maximal_survives_link_mark L aMax⟩
  let cc : Q := ⟨L.common,maximal_survives_link_mark L (shared_upper_is_maximal L)⟩
  have minRR : IsMin rr := fun _ le => rMin le
  have maxAA : IsMax aa := fun _ le => aMax le
  exact not_categoricalOpen_of_minimal_maximal_edge_rectangle
    (show rr < aa from rStrict) minRR maxAA (fun z rz za => outsideInterval z.val rz za)
    (fun eq : cc = aa => apart (congrArg Subtype.val eq).symm)
    (fun eq : ll = rr => different (congrArg Subtype.val eq))
    (show rr ≤ cc from rc) (show ll ≤ aa from left.le) (show ll ≤ cc from L.left_lt_common.le) aIn centerIn cat

/-- The alternating hexagon through the middle link excludes a common
predecessor of opposite tips that fails to lie below the left middle. -/
theorem cross_overlap_below_left (L : TwoMiddleUpperLink x)
    {a b : P} (aMax : IsMax a) (bMax : IsMax b)
    (left : L.left < a) (notRight : ¬ L.right ≤ a) (right : L.right < b)
    {C : Set (WithLowerSet {p : P // p ≠ x})} (cat : IsCategoricalOpen C)
    (aIn : WithLowerSet.toLowerSet (⟨a,maximal_survives_link_mark L aMax⟩ : {p : P // p ≠ x}) ∈ C)
    (bIn : WithLowerSet.toLowerSet (⟨b,maximal_survives_link_mark L bMax⟩ : {p : P // p ≠ x}) ∈ C)
    (centerIn : WithLowerSet.toLowerSet (⟨L.common,maximal_survives_link_mark L (shared_upper_is_maximal L)⟩ : {p : P // p ≠ x}) ∈ C) :
    ∀ r : P, r ≤ a → r ≤ b → r ≤ L.left := by
  intro r ra rb
  by_contra rl
  have apart : a ≠ b := fun equal => notRight (equal.symm ▸ right.le)
  have rMin : IsMin r := by
    by_contra nonMin
    have rNonMax : ¬ IsMax r := fun top => apart ((top.eq_of_le ra).symm.trans (top.eq_of_le rb))
    rcases L.middle_cases r ⟨nonMin,rNonMax⟩ with atL | atR
    · exact rl atL.le
    · exact notRight (atR ▸ ra)
  have rStrict : r < a := lt_of_le_of_ne ra (fun equal => rMin.not_lt (equal.symm ▸ left))
  have retained : r ≠ x := fun equal => rl (equal.symm ▸ L.x_lt_left.le)
  have otherRight : L.right ≠ r := fun eq => notRight (eq ▸ ra)
  have otherLeft : L.left ≠ r := fun eq => rl eq.ge
  have outsideInterval (z : P) (rz : r < z) (za : z < a) : False := by
    rcases L.middle_cases z ⟨fun min => min.not_lt rz,fun top => top.not_lt za⟩ with atL | atR
    · exact rl (atL ▸ rz.le)
    · exact notRight (atR ▸ za.le)
  let Q := {p : P // p ≠ x}
  let rr : Q := ⟨r,retained⟩
  let ll : Q := ⟨L.left,L.x_lt_left.ne'⟩
  let mm : Q := ⟨L.right,L.x_lt_right.ne'⟩
  let aa : Q := ⟨a,maximal_survives_link_mark L aMax⟩
  let bb : Q := ⟨b,maximal_survives_link_mark L bMax⟩
  let cc : Q := ⟨L.common,maximal_survives_link_mark L (shared_upper_is_maximal L)⟩
  have minRR : IsMin rr := fun _ le => rMin le
  have maxAA : IsMax aa := fun _ le => aMax le
  exact not_categoricalOpen_of_minimal_maximal_edge_hexagon
    (show rr < aa from rStrict) minRR maxAA (fun z rz za => outsideInterval z.val rz za)
    (fun eq : bb = aa => apart (congrArg Subtype.val eq).symm)
    (fun eq : mm = rr => otherRight (congrArg Subtype.val eq))
    (fun eq : ll = rr => otherLeft (congrArg Subtype.val eq))
    (show rr ≤ bb from rb) (show mm ≤ bb from right.le) (show mm ≤ cc from L.right_lt_common.le)
    (show ll ≤ cc from L.left_lt_common.le) (show ll ≤ aa from left.le)
    aIn bIn centerIn cat

/-- A target chart meeting both sides and the shared maximum supplies
one source chart covering all three maxima. -/
theorem source_triple_of_shared_center_chart (L : TwoMiddleUpperLink x)
    {a b : P} (aMax : IsMax a) (bMax : IsMax b)
    (left : L.left < a) (noR : ¬ L.right ≤ a) (right : L.right < b) (noL : ¬ L.left ≤ b)
    {C : Set (WithLowerSet {p : P // p ≠ x})} (cat : IsCategoricalOpen C)
    (aIn : WithLowerSet.toLowerSet (⟨a,maximal_survives_link_mark L aMax⟩ : {p : P // p ≠ x}) ∈ C)
    (bIn : WithLowerSet.toLowerSet (⟨b,maximal_survives_link_mark L bMax⟩ : {p : P // p ≠ x}) ∈ C)
    (centerIn : WithLowerSet.toLowerSet (⟨L.common,maximal_survives_link_mark L (shared_upper_is_maximal L)⟩ : {p : P // p ≠ x}) ∈ C) :
    IsCategoricalOpen (tripleOpen a b L.common) := by
  let K := TwoMiddleUpperLink.swapSides L
  have apartA : a ≠ L.common := fun eq => noR (eq.symm ▸ L.right_lt_common.le)
  have apartB : b ≠ K.common := fun eq => noL (eq.symm ▸ L.left_lt_common.le)
  have leftOverlap := center_overlap_below_left L aMax apartA left noR cat aIn centerIn
  have rightOverlap := center_overlap_below_left K bMax apartB right noL cat bIn centerIn
  have cross (p : P) (pa : p ≤ a) (pb : p ≤ b) : p ≤ L.common :=
    (cross_overlap_below_left L aMax bMax left noR right cat aIn bIn centerIn p pa pb).trans L.left_lt_common.le
  exact categorical_triple_of_shared_overlap left.le right.le L.left_lt_common.le L.right_lt_common.le
    leftOverlap rightOverlap cross

#print axioms center_overlap_below_left
#print axioms cross_overlap_below_left
#print axioms source_triple_of_shared_center_chart

end FiniteTopology.R139TwoMiddle
