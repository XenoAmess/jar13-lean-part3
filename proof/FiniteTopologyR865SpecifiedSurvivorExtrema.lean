module

public import FiniteTopologyR865FirstRiseCoreSemantic
public import FiniteTopologyR865OriginalExtremaFirstCover
public import FiniteTopologyDeepEightTightCoreLevels
import all FiniteTopologyObstructionStructure

@[expose] public section

namespace FiniteTopology.SpecifiedSurvivor

open Topology ObstructionStructure
universe u

/-- A tall connected order omits at least one point from its two disjoint
extremal levels. The bound is independent of any choice of beat reduction. -/
theorem strict_extrema_budget {T : Type u} [PartialOrder T] [Fintype T] [Nontrivial T]
    (connected : orderComponentCount T = 1) (tall : ¬ HeightLEOne T) :
    (minima T).card + (maxima T).card < Fintype.card T := by
  classical
  let z : T := Classical.arbitrary T
  have iso := nontrivial_connected_no_isolated z
    ((orderComponentCount_eq_one_iff_connected z).mp connected)
  have layers := level_card_sum (P := T) iso
  have midPos : 0 < (middle T).card := by
    by_contra! none
    apply tall
    intro a b c ab bc
    have inMiddle : b ∈ middle T :=
      mem_middle.mpr ⟨not_isMin_iff.mpr ⟨a, ab⟩, not_isMax_iff.mpr ⟨c, bc⟩⟩
    exact (Nat.not_le_of_lt (Finset.card_pos.mpr ⟨b, inMiddle⟩)) none
  omega

/-- The depth gap at the first subdivision forces at least three extrema
on either side of every nonempty beat survivor, even before reaching a core. -/
theorem every_survivor {Q : Type u} [PartialOrder Q] [Fintype Q] [DecidableEq Q]
    {w b j : Nat} (deep : 1 < j) (after : OrderCategoryDepthAt Q w 2 b j)
    {t : Finset Q} [Nonempty t] (path : BeatDeletionPath Finset.univ t) :
    3 ≤ (minima t).card ∧ 3 ≤ (maxima t).card ∧ b ≤ (maxima t).card := by
  have profile := path.survivor_orderCategoryDepthAt after
  have enough : b ≤ (maxima t).card := Nat.le_of_not_gt fun small =>
    profile.1.2 _ small (hasCategoricalOpenCover_maxima t)
  have many : ¬ ((minima t).card ≤ 2 ∨ (maxima t).card ≤ 2) := by
    intro few
    obtain ⟨stable, depth⟩ := profile.2.2
    have cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision t 1)) 2 :=
      R865FirstRiseExtrema.firstCover_of_few_extrema t few
    have early := (leastStableSubdivisionDepth_le_iff stable 1).mpr ⟨cover, stable.2 1⟩
    omega
  omega

/-- The profile on either side may have any realization category.
Only the stable value two and the crossing of depth one are used here. -/
theorem crossing {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P]
    {Q : Type u} [PartialOrder Q] [Fintype Q] [DecidableEq Q]
    {v w a b i j : Nat} (shallow : i ≤ 1) (deep : 1 < j)
    (before : OrderCategoryDepthAt P v 2 a i) (after : OrderCategoryDepthAt Q w 2 b j) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2 ∧
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision Q 1)) 2 := by
  obtain ⟨s, ds⟩ := before.2.2
  obtain ⟨t, dt⟩ := after.2.2
  refine ⟨((leastStableSubdivisionDepth_le_iff s 1).mp (ds.le.trans shallow)).1, ?_⟩
  intro cover
  have early := (leastStableSubdivisionDepth_le_iff t 1).mpr ⟨cover, t.2 1⟩
  omega

#print axioms strict_extrema_budget
#print axioms every_survivor
#print axioms crossing
end FiniteTopology.SpecifiedSurvivor
