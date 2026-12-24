module

public import FiniteTopologyR139TwoMiddleSourcePairCover
public import FiniteTopologyModernTwoMiddleDeepLink
public import FiniteTopologyR139ExposedCycleObstructions
public import FiniteTopologyR139MaximalOrdinaryDrop
public import FiniteTopologyR139TwoMiddleCompatibleAnchors

@[expose] public section

namespace FiniteTopology.R139TwoMiddle

open Topology ObstructionStructure Set

section Folds

variable {P : Type*} [PartialOrder P] [Finite P] {x a b p : P}

private theorem pair_open_lower : IsLowerSet (pairOpen a b) :=
  fun _ _ le h => h.imp le.trans le.trans

private theorem chart_contains_lower
    {C : Set (WithLowerSet {z : P // z ≠ x})} (cat : IsCategoricalOpen C)
    (ha : a ≠ x) (hb : b ≠ x)
    (inA : WithLowerSet.toLowerSet (⟨a,ha⟩ : {z : P // z ≠ x}) ∈ C)
    (inB : WithLowerSet.toLowerSet (⟨b,hb⟩ : {z : P // z ≠ x}) ∈ C)
    {z : P} (away : z ≠ x) (below : z ≤ a ∨ z ≤ b) :
    WithLowerSet.toLowerSet (⟨z,away⟩ : {z : P // z ≠ x}) ∈ C := by
  rcases below with left | right
  · exact (IsLowerSet.isOpen_iff_isLowerSet.mp cat.1) left inA
  · exact (IsLowerSet.isOpen_iff_isLowerSet.mp cat.1) right inB

/-- If the part of a two-peak chart above the mark lies under one retained
vertex, fold that whole part upward onto it before transporting the chart. -/
theorem cone_fold_pair_open (away : p ≠ x)
    (dominates : ∀ z : P, z ≤ a ∨ z ≤ b → x ≤ z → z ≤ p)
    {C : Set (WithLowerSet {z : P // z ≠ x})} (cat : IsCategoricalOpen C)
    (ha : a ≠ x) (hb : b ≠ x)
    (inA : WithLowerSet.toLowerSet (⟨a,ha⟩ : {z : P // z ≠ x}) ∈ C)
    (inB : WithLowerSet.toLowerSet (⟨b,hb⟩ : {z : P // z ≠ x}) ∈ C)
    (inP : WithLowerSet.toLowerSet (⟨p,away⟩ : {z : P // z ≠ x}) ∈ C) :
    IsCategoricalOpen (pairOpen a b) := by
  classical
  let f (z : P) : P := if x ≤ z then p else z
  have retained (z : P) : f z ≠ x := by
    by_cases high : x ≤ z
    · simpa only [f, if_pos high] using away
    · simpa only [f, if_neg high] using (fun same : z = x => high same.ge)
  let move : pairOpen a b →o {z : P // z ≠ x} :=
    ⟨fun z => ⟨f z.val.ofLowerSet, retained z.val.ofLowerSet⟩, by
      intro u v le
      have ordered : u.val.ofLowerSet ≤ v.val.ofLowerSet := le
      change f u.val.ofLowerSet ≤ f v.val.ofLowerSet
      by_cases aboveV : x ≤ v.val.ofLowerSet
      · by_cases aboveU : x ≤ u.val.ofLowerSet
        · simp only [f, if_pos aboveV, if_pos aboveU, le_refl]
        · simpa only [f, if_neg aboveU, if_pos aboveV] using
            ordered.trans (dominates v.val.ofLowerSet v.property aboveV)
      · have nad : ¬ x ≤ u.val.ofLowerSet := fun h => aboveV (h.trans ordered)
        simpa only [f, if_neg nad, if_neg aboveV] using ordered⟩
  apply categorical_of_survivor_fold pair_open_lower cat move
  · intro z
    change z.val.ofLowerSet ≤ f z.val.ofLowerSet
    by_cases high : x ≤ z.val.ofLowerSet
    · simpa only [f, if_pos high] using dominates z.val.ofLowerSet z.property high
    · simp only [f, if_neg high, le_refl]
  · intro z
    by_cases high : x ≤ z.val.ofLowerSet
    · exact (show move z = ⟨p,away⟩ from Subtype.ext (if_pos high)).symm ▸ inP
    · have equal : move z = ⟨z.val.ofLowerSet, fun h => high h.ge⟩ := Subtype.ext (if_neg high)
      exact equal.symm ▸ chart_contains_lower cat ha hb inA inB _ z.property

/-- A minimal mark can be moved to a retained point below every strict
successor in a two-peak chart, leaving all other points fixed. -/
theorem one_point_fold_pair_open (minimal : IsMin x) (up : x < p)
    (least : ∀ z : P, z ≤ a ∨ z ≤ b → x < z → p ≤ z)
    {C : Set (WithLowerSet {z : P // z ≠ x})} (cat : IsCategoricalOpen C)
    (ha : a ≠ x) (hb : b ≠ x)
    (inA : WithLowerSet.toLowerSet (⟨a,ha⟩ : {z : P // z ≠ x}) ∈ C)
    (inB : WithLowerSet.toLowerSet (⟨b,hb⟩ : {z : P // z ≠ x}) ∈ C)
    (inP : WithLowerSet.toLowerSet (⟨p,up.ne'⟩ : {z : P // z ≠ x}) ∈ C) :
    IsCategoricalOpen (pairOpen a b) := by
  classical
  let f (z : P) : P := if z = x then p else z
  have retained (z : P) : f z ≠ x := by
    by_cases same : z = x
    · simpa only [f, if_pos same] using up.ne'
    · simpa only [f, if_neg same] using same
  let move : pairOpen a b →o {z : P // z ≠ x} :=
    ⟨fun z => ⟨f z.val.ofLowerSet, retained z.val.ofLowerSet⟩, by
      intro u v le
      have ordered : u.val.ofLowerSet ≤ v.val.ofLowerSet := le
      change f u.val.ofLowerSet ≤ f v.val.ofLowerSet
      by_cases sameV : v.val.ofLowerSet = x
      · have sameU : u.val.ofLowerSet = x := le_antisymm (sameV ▸ ordered) (minimal (sameV ▸ ordered))
        simp only [f, if_pos sameU, if_pos sameV, le_refl]
      · by_cases sameU : u.val.ofLowerSet = x
        · have high : x < v.val.ofLowerSet := lt_of_le_of_ne (sameU ▸ ordered) (Ne.symm sameV)
          simpa only [f, if_pos sameU, if_neg sameV] using least v.val.ofLowerSet v.property high
        · simpa only [f, if_neg sameU, if_neg sameV] using ordered⟩
  apply categorical_of_survivor_fold pair_open_lower cat move
  · intro z
    change z.val.ofLowerSet ≤ f z.val.ofLowerSet
    by_cases same : z.val.ofLowerSet = x
    · change z.val.ofLowerSet ≤ (if z.val.ofLowerSet = x then p else z.val.ofLowerSet)
      rw [if_pos same, same]
      exact up.le
    · simp only [f, if_neg same, le_refl]
  · intro z
    by_cases same : z.val.ofLowerSet = x
    · exact (show move z = ⟨p,up.ne'⟩ from Subtype.ext (if_pos same)).symm ▸ inP
    · have equal : move z = ⟨z.val.ofLowerSet, same⟩ := Subtype.ext (if_neg same)
      exact equal.symm ▸ chart_contains_lower cat ha hb inA inB _ z.property

end Folds

section TwoMiddle

variable {P : Type*} [PartialOrder P] [Fintype P] {x : P}

private theorem common_is_max (L : TwoMiddleUpperLink x) : IsMax L.common := by
  apply isMax_iff_forall_not_lt.mpr
  intro q higher
  exact higher.ne' (L.common_unique q (L.left_lt_common.trans higher) (L.right_lt_common.trans higher))

private theorem max_away (L : TwoMiddleUpperLink x) {a : P} (aMax : IsMax a) : a ≠ x := by
  intro same
  subst a
  exact aMax.not_lt L.x_lt_left

private theorem common_pair_excluded (L : TwoMiddleUpperLink x)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) (maxima P).card)
    {a : P} (aMax : IsMax a) (apart : a ≠ L.common)
    (left : L.left < a) (notRight : ¬ L.right ≤ a)
    {C : Set (WithLowerSet {p : P // p ≠ x})}
    (aIn : WithLowerSet.toLowerSet (⟨a,max_away L aMax⟩ : {p : P // p ≠ x}) ∈ C)
    (centerIn : WithLowerSet.toLowerSet (⟨L.common,max_away L (common_is_max L)⟩ : {p : P // p ≠ x}) ∈ C) :
    ¬ IsCategoricalOpen C := by
  classical
  have outside : ∃ r : P, r ≤ a ∧ r ≤ L.common ∧ ¬ r ≤ L.left := by
    by_contra! all
    apply pair_open_not_categorical_of_tight_maxima ordinary aMax (common_is_max L) apart
    exact compatible_anchors_pair_open
      left.le L.left_lt_common.le (le_refl _) (le_refl _) (fun z za zc => ⟨all z za zc, all z za zc⟩)
  obtain ⟨r,ra,rc,rl⟩ := outside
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
  let aa : Q := ⟨a,max_away L aMax⟩
  let cc : Q := ⟨L.common,max_away L (common_is_max L)⟩
  have minRR : IsMin rr := fun _ le => rMin le
  have maxAA : IsMax aa := fun _ le => aMax le
  exact not_categoricalOpen_of_minimal_maximal_edge_rectangle
    (show rr < aa from rStrict) minRR maxAA (fun z rz za => outsideInterval z.val rz za)
    (fun eq : cc = aa => apart (congrArg Subtype.val eq).symm)
    (fun eq : ll = rr => different (congrArg Subtype.val eq))
    (show rr ≤ cc from rc) (show ll ≤ aa from left.le) (show ll ≤ cc from L.left_lt_common.le) aIn centerIn

private def swap_middle (L : TwoMiddleUpperLink x) : TwoMiddleUpperLink x :=
  ⟨L.right,L.left,L.common,L.x_lt_right,L.x_lt_left,L.right_middle,L.left_middle,
   L.off_right,L.off_left,L.right_lt_common,L.left_lt_common,
   fun y mid => (L.middle_cases y mid).symm, fun y above => (L.covers y above).symm,
   fun y r l => L.common_unique y l r⟩

private theorem good_pair_excluded (L : TwoMiddleUpperLink x) (minimal : IsMin x)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) (maxima P).card)
    {a b : P} (aMax : IsMax a) (bMax : IsMax b) (apart : a ≠ b)
    (ha : a = L.common ∨ ¬ L.right ≤ a) (hb : b = L.common ∨ ¬ L.right ≤ b)
    {C : Set (WithLowerSet {p : P // p ≠ x})}
    (aIn : WithLowerSet.toLowerSet (⟨a,max_away L aMax⟩ : {p : P // p ≠ x}) ∈ C)
    (bIn : WithLowerSet.toLowerSet (⟨b,max_away L bMax⟩ : {p : P // p ≠ x}) ∈ C) :
    ¬ IsCategoricalOpen C := by
  classical
  intro cat
  let Q := {p : P // p ≠ x}
  let aa : Q := ⟨a,max_away L aMax⟩
  let bb : Q := ⟨b,max_away L bMax⟩
  have failed := pair_open_not_categorical_of_tight_maxima ordinary aMax bMax apart
  have cone (p : P) (away : p ≠ x) (pIn : WithLowerSet.toLowerSet (⟨p,away⟩ : Q) ∈ C)
      (dominates : ∀ z : P, z ≤ a ∨ z ≤ b → x ≤ z → z ≤ p) : False :=
    failed (cone_fold_pair_open away dominates cat (max_away L aMax) (max_away L bMax) aIn bIn pIn)
  have highLeft {q : P} (excludes : ¬ L.right ≤ q) (high : x < q) : L.left ≤ q :=
    (L.covers q high).resolve_right excludes
  by_cases eqA : a = L.common
  · subst a
    have noRight := hb.resolve_left apart.symm
    by_cases high : x < b
    · have step : L.left < b := lt_of_le_of_ne (highLeft noRight high)
        (fun eq => bMax.not_lt (eq ▸ L.left_lt_common))
      exact common_pair_excluded L ordinary bMax apart.symm step noRight bIn aIn cat
    · exact cone L.common (max_away L aMax) aIn (fun z mem above =>
        mem.elim id (fun below => (high (lt_of_le_of_ne (above.trans below) (max_away L bMax).symm)).elim))
  by_cases eqB : b = L.common
  · subst b
    have noRight := ha.resolve_left eqA
    by_cases high : x < a
    · have step : L.left < a := lt_of_le_of_ne (highLeft noRight high)
        (fun eq => aMax.not_lt (eq ▸ L.left_lt_common))
      exact common_pair_excluded L ordinary aMax apart step noRight aIn bIn cat
    · exact cone L.common (max_away L bMax) bIn (fun z mem above =>
        mem.elim (fun below => (high (lt_of_le_of_ne (above.trans below) (max_away L aMax).symm)).elim) id)
  have noA := ha.resolve_left eqA
  have noB := hb.resolve_left eqB
  by_cases high : x < a ∨ x < b
  · have liesBelow : L.left ≤ a ∨ L.left ≤ b := high.imp (highLeft noA) (highLeft noB)
    have pivot := chart_contains_lower cat (max_away L aMax) (max_away L bMax) aIn bIn L.x_lt_left.ne' liesBelow
    have least (z : P) (inside : z ≤ a ∨ z ≤ b) (above : x < z) : L.left ≤ z := by
      apply highLeft _ above
      intro bad
      exact inside.elim (fun za => noA (bad.trans za)) (fun zb => noB (bad.trans zb))
    exact failed (one_point_fold_pair_open minimal L.x_lt_left least cat
      (max_away L aMax) (max_away L bMax) aIn bIn pivot)
  · exact cone a (max_away L aMax) aIn (fun z inside above =>
      inside.elim id (fun zb => (high (Or.inr
        (lt_of_le_of_ne (above.trans zb) (max_away L bMax).symm))).elim))

/-- With two middle points and ordinary category equal to the number of
maxima, any categorical cover after a minimal weak deletion has at least
the ceiling of half the number of source maxima incremented by one. -/
theorem twice_target_cover_ge_maxima_succ_of_minimal_two_middle
    (L : TwoMiddleUpperLink x) (minimal : IsMin x)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) (maxima P).card)
    {b : Nat} (after : HasCategoricalOpenCover (WithLowerSet {p : P // p ≠ x}) b) :
    (maxima P).card + 1 ≤ 2 * b := by
  classical
  let sides (K : TwoMiddleUpperLink x) :=
    (maxima P).filter fun q => q = K.common ∨ ¬ K.right ≤ q
  have cardBound (K : TwoMiddleUpperLink x) : (sides K).card ≤ b := by
    obtain ⟨chart,cat,covers⟩ := after
    choose idx present using fun p : sides K => covers
      (WithLowerSet.toLowerSet (⟨p.val,max_away K (mem_maxima.mp (Finset.mem_filter.mp p.property).1)⟩ :
        {z : P // z ≠ x}))
    have injective : Function.Injective idx := by
      intro a c same
      by_contra diff
      have aData := Finset.mem_filter.mp a.property
      have cData := Finset.mem_filter.mp c.property
      exact good_pair_excluded K minimal ordinary (mem_maxima.mp aData.1) (mem_maxima.mp cData.1)
        (fun eq => diff (Subtype.ext eq)) aData.2 cData.2 (present a) (same.symm ▸ present c) (cat (idx a))
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective idx injective
  let K := swap_middle L
  have both {q : P} (top : IsMax q) (left : L.left ≤ q) (right : L.right ≤ q) : q = L.common := by
    have actualL := lt_of_le_of_ne left (fun eq => top.not_lt (eq ▸ L.left_lt_common))
    have actualR := lt_of_le_of_ne right (fun eq => top.not_lt (eq ▸ L.right_lt_common))
    exact L.common_unique q actualL actualR
  have allMax : sides L ∪ sides K = maxima P := by
    ext q
    simp only [Finset.mem_union, sides, Finset.mem_filter]
    constructor
    · exact fun hit => hit.elim And.left And.left
    · intro top
      by_cases right : L.right ≤ q
      · by_cases left : L.left ≤ q
        · exact Or.inl ⟨top,Or.inl (both (mem_maxima.mp top) left right)⟩
        · exact Or.inr ⟨top,Or.inr left⟩
      · exact Or.inl ⟨top,Or.inr right⟩
  have intersects : 1 ≤ (sides L ∩ sides K).card := by
    apply Finset.card_pos.mpr
    refine ⟨L.common, Finset.mem_inter.mpr ⟨?_,?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨mem_maxima.mpr (common_is_max L),Or.inl rfl⟩
    · exact Finset.mem_filter.mpr ⟨mem_maxima.mpr (common_is_max L),Or.inl rfl⟩
  have count := Finset.card_union_add_card_inter (sides L) (sides K)
  rw [allMax] at count
  have left := cardBound L
  have right := cardBound K
  omega

/-- The two-middle bound requires no specific layer size. It also covers
maximal marks, where a single principal chart restores the point. -/
theorem floor_of_two_middle_tight_maxima
    (core : NoBeat P) (few : (middle P).card ≤ 2)
    (weak : IsWeakPoint x)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) (maxima P).card)
    {b : Nat} (after : HasCategoricalOpenCover (WithLowerSet {p : P // p ≠ x}) b) :
    (maxima P).card ≤ b + 1 ∨ (maxima P).card + 1 ≤ 2 * b := by
  classical
  rcases noBeat_weak_extremal_of_middle_le_two core few weak with minimal | maximal
  · apply Or.inr
    rcases weak with beneath | above
    · letI := beneath
      obtain ⟨p⟩ : Nonempty (WithUpperSet {z : P // z < x}) := inferInstance
      exact (minimal.not_lt p.ofUpperSet.property).elim
    · obtain ⟨L⟩ := twoMiddleUpperLink_of_contractible core few above
      exact twice_target_cover_ge_maxima_succ_of_minimal_two_middle L minimal ordinary after
  · exact Or.inl (ordinary_le_succ_of_maximal_deletion maximal ordinary after)

end TwoMiddle

#print axioms cone_fold_pair_open
#print axioms one_point_fold_pair_open
#print axioms twice_target_cover_ge_maxima_succ_of_minimal_two_middle
#print axioms floor_of_two_middle_tight_maxima

end FiniteTopology.R139TwoMiddle
