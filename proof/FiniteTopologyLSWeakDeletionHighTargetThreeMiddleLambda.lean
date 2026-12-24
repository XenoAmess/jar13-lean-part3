module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetFourMiddleObstructions
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetTwoMinimumPairs
public import FiniteTopologyObstructionStructure
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

/-- When one tip has no middle point below it and there are at most
three minima, a tight target pair is separated by a free-edge square. -/
theorem two_maxima_separated_of_no_middle_below_one_three_minima
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ z : C, ¬ (IsMin z ∧ IsMax z))
    (fewMinima : (minima C).card ≤ 3)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {A B : C} (AM : IsMax A) (BM : IsMax B) (ne : A ≠ B)
    (noMid : ∀ {z : C}, IsMiddle z → ¬ z < A)
    {U : Set (WithLowerSet P)} (hA : WithLowerSet.toLowerSet (d.toSource A) ∈ U)
    (hB : WithLowerSet.toLowerSet (d.toSource B) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  have AMin : ¬ IsMin A := fun h => noIsolated A ⟨h, AM⟩
  have BMin : ¬ IsMin B := fun h => noIsolated B ⟨h, BM⟩
  let mins (z : C) := (minima C).filter (· < z)
  have member {y z : C} : y ∈ mins z ↔ IsMin y ∧ y < z := by simp [mins, mem_minima]
  have two {y : C} (nonmin : ¬ IsMin y) : 2 ≤ (mins y).card := by
    obtain ⟨v, w, vw, vm, wm, vy, wy⟩ := exists_two_minima_below core nonmin
    exact Finset.one_lt_card.mpr ⟨v, member.mpr ⟨vm,vy⟩, w, member.mpr ⟨wm,wy⟩, vw⟩
  let common := mins A ∩ mins B
  have someCommon : common.Nonempty := by
    by_contra H
    have unionSmall : (mins A ∪ mins B).card ≤ 3 :=
      (Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans fewMinima
    have noCommon := Finset.not_nonempty_iff_eq_empty.mp H
    have sum := Finset.card_union_add_card_inter (mins A) (mins B)
    change _ + common.card = _ at sum
    rw [noCommon, Finset.card_empty] at sum
    have nA := two AMin
    have nB := two BMin
    omega
  have grow {z : C} (zA : z ≤ A) (zB : z ≤ B) : z < A ∧ z < B := by
    constructor
    · exact lt_of_le_of_ne zA (fun eq => ne (le_antisymm (eq ▸ zB) (AM (eq ▸ zB))))
    · exact lt_of_le_of_ne zB (fun eq => ne (le_antisymm (BM (eq ▸ zA)) (eq ▸ zA)))
  by_cases wide : 1 < common.card
  · obtain ⟨u, hu, v, hv, uv⟩ := Finset.one_lt_card.mp wide
    obtain ⟨uA, uB⟩ := Finset.mem_inter.mp hu
    obtain ⟨vA, vB⟩ := Finset.mem_inter.mp hv
    have free (z : C) : ¬ (u < z ∧ z < A) := by
      rintro ⟨uz,zA⟩
      exact noMid ⟨fun h => h.not_lt uz, fun h => h.not_lt zA⟩ zA
    exact d.not_categoricalOpen_free_edge_rectangle weak uv ne (member.mp uA).1 AM
      (member.mp uA).2 (member.mp uB).2.le (member.mp vA).2.le (member.mp vB).2.le free hA hB
  · obtain ⟨u, hu⟩ := someCommon
    obtain ⟨uA, uB⟩ := Finset.mem_inter.mp hu
    have biggest (z : C) (zA : z ≤ A) (zB : z ≤ B) : z ≤ u := by
      obtain ⟨zA', zB'⟩ := grow zA zB
      have zm : IsMin z := by
        by_contra min
        exact noMid ⟨min, fun h => h.not_lt zA'⟩ zA'
      have zmem : z ∈ common := Finset.mem_inter.mpr
        ⟨member.mpr ⟨zm,zA'⟩, member.mpr ⟨zm,zB'⟩⟩
      exact (Finset.card_le_one.mp (by omega) z zmem u hu).le
    have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair AM BM ne
      (contractible_pair_union_of_greatest_common_lower
        (member.mp uA).2.le (member.mp uB).2.le biggest)
    have nonzero : 0 < (maxima C).card := Finset.card_pos.mpr ⟨A,mem_maxima.mpr AM⟩
    exact (ordinary.2 _ (by omega) cover).elim

set_option maxHeartbeats 800000 in
theorem two_maxima_separated_of_weakDeletion_three_middle_lambda
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ z : C, ¬ (IsMin z ∧ IsMax z))
    (fewMinima : (minima C).card ≤ 3)
    {i j k : C} (im : IsMiddle i)
    (ij : i < j) (ik : i < k) (jk : j ≠ k) (notJK : ¬ j < k) (notKJ : ¬ k < j)
    (allMiddle : ∀ ⦃z : C⦄, IsMiddle z → z = i ∨ z = j ∨ z = k)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  have competing {r s : C} (rs : r < s) : ∃ z : C, z < s ∧ ¬ z ≤ r := by
    by_contra! greatest
    exact (core s).2 ⟨r, rs, greatest⟩
  have existsThird {z : C} (iz : i < z) (forbid : ∀ y, IsMiddle y → y < z → y ≤ i) :
      ∃ r : C, IsMin r ∧ r < z ∧ ¬ r ≤ i := by
    obtain ⟨r, rz, ri⟩ := competing iz
    have rm : IsMin r := by
      by_contra notMin
      exact ri (forbid r ⟨notMin, fun h => h.not_lt rz⟩ rz)
    exact ⟨r, rm, rz, ri⟩
  obtain ⟨p, q, pq, pm, qm, pi, qi⟩ := exists_two_minima_below core im.1
  obtain ⟨r, rm, rj, ri⟩ := existsThird ij (fun z zm zj => by
    rcases allMiddle zm with eq | eq | eq
    · exact eq.le
    · exact (lt_irrefl _ (eq ▸ zj)).elim
    · exact (notKJ (eq ▸ zj)).elim)
  have minList {z : C} (zm : IsMin z) : z = p ∨ z = q ∨ z = r := by
    have pr : p ≠ r := fun e => ri (e ▸ pi.le)
    have qr : q ≠ r := fun e => ri (e ▸ qi.le)
    have sub : ({p, q, r} : Finset C) ⊆ minima C := by
      intro y mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl | rfl
      · exact mem_minima.mpr pm
      · exact mem_minima.mpr qm
      · exact mem_minima.mpr rm
    have card : ({p,q,r} : Finset C).card = 3 := by simp [pq,pr,qr]
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    have yes := mem_minima.mpr zm
    rw [← eq] at yes
    simpa only [Finset.mem_insert, Finset.mem_singleton] using yes
  have rk : r < k := by
    obtain ⟨w, wm, wk, wi⟩ := existsThird ik (fun z zm zk => by
      rcases allMiddle zm with eq | eq | eq
      · exact eq.le
      · exact (notJK (eq ▸ zk)).elim
      · exact (lt_irrefl _ (eq ▸ zk)).elim)
    rcases minList wm with eq | eq | eq
    · exact (wi (eq.symm ▸ pi.le)).elim
    · exact (wi (eq.symm ▸ qi.le)).elim
    · exact eq ▸ wk
  have allBelowJ {z : C} (zm : IsMin z) : z < j := by
    rcases minList zm with eq | eq | eq
    · exact eq.symm ▸ pi.trans ij
    · exact eq.symm ▸ qi.trans ij
    · exact eq.symm ▸ rj
  have allBelowK {z : C} (zm : IsMin z) : z < k := by
    rcases minList zm with eq | eq | eq
    · exact eq.symm ▸ pi.trans ik
    · exact eq.symm ▸ qi.trans ik
    · exact eq.symm ▸ rk
  have both {y : C} : j < y ↔ k < y := by
    constructor
    · intro jy
      obtain ⟨z, zy, zj⟩ := competing jy
      have zm : IsMiddle z := ⟨fun h => zj (allBelowJ h).le, fun h => h.not_lt zy⟩
      rcases allMiddle zm with eq | eq | eq
      · exact (zj (eq.symm ▸ ij.le)).elim
      · exact (zj eq.le).elim
      · exact eq ▸ zy
    · intro ky
      obtain ⟨z, zy, zk⟩ := competing ky
      have zm : IsMiddle z := ⟨fun h => zk (allBelowK h).le, fun h => h.not_lt zy⟩
      rcases allMiddle zm with eq | eq | eq
      · exact (zk (eq.symm ▸ ik.le)).elim
      · exact eq ▸ zy
      · exact (zk eq.le).elim
  have below_small {z y : C} (zm : IsMiddle z) (zy : z < y) (notJ : ¬ j < y) : z = i := by
    rcases allMiddle zm with eq | eq | eq
    · exact eq
    · exact (notJ (eq ▸ zy)).elim
    · exact (notJ (both.mpr (eq ▸ zy))).elim
  have rBelow {y : C} (iy : i < y) : r < y := by
    by_cases jy : j < y
    · exact rj.trans jy
    obtain ⟨z, zm, zy, zi⟩ := existsThird iy (fun w wm wy => (below_small wm wy jy).le)
    rcases minList zm with eq | eq | eq
    · exact (zi (eq.symm ▸ pi.le)).elim
    · exact (zi (eq.symm ▸ qi.le)).elim
    · exact eq ▸ zy
  have rFree {y : C} (small : ¬ j < y) : ∀ z, ¬ (r < z ∧ z < y) := by
    rintro z ⟨rz, zy⟩
    have zm : IsMiddle z := ⟨fun h => h.not_lt rz, fun h => h.not_lt zy⟩
    exact ri (show r ≤ i from (below_small zm zy small) ▸ rz.le)
  have pairWithNoMiddle {A B : C} (AM : IsMax A) (BM : IsMax B) (ne : A ≠ B) (no : ¬ i < A)
      (hA : WithLowerSet.toLowerSet (d.toSource A) ∈ U)
      (hB : WithLowerSet.toLowerSet (d.toSource B) ∈ U) : ¬ IsCategoricalOpen U := by
    apply two_maxima_separated_of_no_middle_below_one_three_minima d weak core
      noIsolated fewMinima ordinary AM BM ne (fun {z} zm zA => ?_) hA hB
    rcases allMiddle zm with eq | eq | eq
    · exact no (eq ▸ zA)
    · exact no (ij.trans (eq ▸ zA))
    · exact no (ik.trans (eq ▸ zA))
  have rp : r ≠ p := fun eq => ri (eq.symm ▸ pi.le)
  by_cases ia : i < a
  · by_cases ib : i < b
    · by_cases ja : j < a
      · by_cases jb : j < b
        · have rCover : r ⋖ j := ⟨rj, fun z rz zj => by
            have zm : IsMiddle z := ⟨fun h => h.not_lt rz, fun h => h.not_lt zj⟩
            rcases allMiddle zm with eq | eq | eq
            · exact ri (eq ▸ rz.le)
            · exact lt_irrefl _ (eq ▸ zj)
            · exact notKJ (eq ▸ zj)⟩
          have jCover : j ⋖ a := ⟨ja, fun z jz za => by
            have zm : IsMiddle z := ⟨fun h => h.not_lt jz, fun h => h.not_lt za⟩
            rcases allMiddle zm with eq | eq | eq
            · exact asymm ij (eq ▸ jz)
            · exact lt_irrefl _ (eq ▸ jz)
            · exact notJK (eq ▸ jz)⟩
          exact d.not_categoricalOpen_free_triangle_octahedron weak rp jk ab rm am rCover jCover
            rj rk (pi.trans ij) (pi.trans ik) ja jb (both.mp ja) (both.mp jb) ha hb
        · exact d.not_categoricalOpen_free_edge_rectangle weak
            rp ab.symm rm bm
            (rBelow ib) (rBelow ia).le (pi.trans ib).le (pi.trans ia).le (rFree jb) hb ha
      · exact d.not_categoricalOpen_free_edge_rectangle weak
          rp ab rm am
          (rBelow ia) (rBelow ib).le (pi.trans ia).le (pi.trans ib).le (rFree ja) ha hb
    · exact pairWithNoMiddle bm am ab.symm ib hb ha
  · exact pairWithNoMiddle am bm ab ia ha hb

end FiniteTopology
