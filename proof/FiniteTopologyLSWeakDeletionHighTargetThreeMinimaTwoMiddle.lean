module

public import FiniteTopology
public import FiniteTopologyFacePoset
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetCommonContractible
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddle
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleThreeMinima
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyObstructionStructure
public import FiniteTopologySmallLSComponents
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

theorem allMiddleEq {C : Type v} [PartialOrder C] [Fintype C]
    (few : (middle C).card ≤ 2) {i j z : C}
    (im : IsMiddle i) (jm : IsMiddle j) (zm : IsMiddle z) (ij : i ≠ j) : z = i ∨ z = j := by
  classical
  by_contra! none
  have three := card_three_of_mem_distinct (mem_middle.mpr zm)
    (mem_middle.mpr im) (mem_middle.mpr jm) none.1 none.2 ij
  omega

theorem middle_incomparable_of_three_minima_two_middle
    {C : Type v} [PartialOrder C] [Fintype C] (core : NoBeat C)
    (minCount : (minima C).card ≤ 3) (midCount : (middle C).card ≤ 2)
    {i j : C} (im : IsMiddle i) (jm : IsMiddle j) : ¬ i < j := by
  classical
  intro ij
  obtain ⟨w, wj, gap⟩ : ∃ w : C, w < j ∧ ¬ w ≤ i := by
    by_contra! greatest
    exact (core j).2 ⟨i, ij, greatest⟩
  have wm : IsMin w := by
    apply Classical.byContradiction
    intro notMin
    have wMid : IsMiddle w := ⟨notMin, fun max => max.not_lt wj⟩
    exact (allMiddleEq midCount im jm wMid ij.ne).elim (fun eq => gap eq.le) wj.ne
  obtain ⟨p, q, pq, pm, qm, pi, qi⟩ := exists_two_minima_below core im.1
  have wp : p ≠ w := fun eq => gap (eq ▸ pi.le)
  have wq : q ≠ w := fun eq => gap (eq ▸ qi.le)
  obtain ⟨t, jt⟩ := not_isMax_iff.mp jm.2
  refine (core t).2 ⟨j, jt, fun y yt => ?_⟩
  by_cases ym : IsMin y
  · rcases one_of_three_minima minCount pm qm wm ym pq wp wq with rfl | rfl | rfl
    · exact (pi.trans ij).le
    · exact (qi.trans ij).le
    · exact wj.le
  · have yMid : IsMiddle y := ⟨ym, fun max => max.not_lt yt⟩
    rcases allMiddleEq midCount im jm yMid ij.ne with rfl | rfl
    · exact ij.le
    · exact le_rfl

theorem contractible_common_of_two_middle_one_shared_minimum
    {C : Type v} [PartialOrder C] [Fintype C] (core : NoBeat C)
    (fewMinima : (minima C).card ≤ 3) (fewMiddle : (middle C).card ≤ 2)
    {i j a b p : C} (im : IsMiddle i) (jm : IsMiddle j) (ij : i ≠ j)
    (am : IsMax a) (ab : a ≠ b)
    (ia : i < a) (ib : i < b) (ja : j < a) (jb : j < b)
    (pm : IsMin p) (pi : p < i) (pj : p < j)
    (unique : ∀ u, IsMin u → u < i → u < j → u = p) :
    ContractibleSpace (WithLowerSet {z : C // z ≤ a ∧ z ≤ b}) := by
  classical
  have getApart {z : C} (zm : IsMiddle z) :
      ∃ u, IsMin u ∧ u < z ∧ u ≠ p := by
    obtain ⟨l, r, lr, lm, rm, lz, rz⟩ := exists_two_minima_below core zm.1
    by_cases lp : l = p
    · exact ⟨r, rm, rz, fun rp => lr (lp.trans rp.symm)⟩
    · exact ⟨l, lm, lz, lp⟩
  obtain ⟨u, um, ui, up⟩ := getApart im
  obtain ⟨v, vm, vj, vp⟩ := getApart jm
  have notUJ : ¬ u < j := fun uj => up (unique u um ui uj)
  have notVI : ¬ v < i := fun vi => vp (unique v vm vi vj)
  have uv : u ≠ v := fun same => notUJ (same.symm ▸ vj)
  have vu : v ≠ u := uv.symm
  have iu : i ≠ u := fun eq => im.1 (eq.symm ▸ um)
  have iv : i ≠ v := fun eq => im.1 (eq.symm ▸ vm)
  have ju : j ≠ u := fun eq => jm.1 (eq.symm ▸ um)
  have jv : j ≠ v := fun eq => jm.1 (eq.symm ▸ vm)
  let D := {z : C // z ≤ a ∧ z ≤ b}
  let pD : D := ⟨p, ⟨(pi.trans ia).le, (pi.trans ib).le⟩⟩
  let iD : D := ⟨i, ⟨ia.le, ib.le⟩⟩
  let jD : D := ⟨j, ⟨ja.le, jb.le⟩⟩
  have strictBelow (z : D) : z.val < a :=
    lt_of_le_of_ne z.property.1 (fun eq => ab (le_antisymm (eq ▸ z.property.2) (am (eq ▸ z.property.2))))
  have atMaxFrom (z : D) (notMin : ¬ IsMin z.val) : z = iD ∨ z = jD := by
    exact (allMiddleEq fewMiddle im jm ⟨notMin, fun m => m.not_lt (strictBelow z)⟩ ij).imp
      Subtype.ext Subtype.ext
  let grow (z : D) : D := if z.val = u then iD else if z.val = v then jD else z
  have raise (z : D) : z ≤ grow z := by
    by_cases zu : z.val = u
    · simp [grow, zu]
      exact show z.val ≤ i from zu.symm ▸ ui.le
    by_cases zv : z.val = v
    · simp [grow, zu, zv, vu]
      exact show z.val ≤ j from zv.symm ▸ vj.le
    · simp [grow, zu, zv]
  let f : D →o D := ⟨grow, by
    intro y z yz
    rcases lt_or_eq_of_le yz with strict | rfl
    · have zNotMin : ¬ IsMin z.val := fun m => m.not_lt (show y.val < z.val from strict)
      by_cases yu : y.val = u
      · rcases atMaxFrom z zNotMin with zi | zj
        · rw [zi]
          simp [grow, yu, iD, iu, iv]
        · have zj' : z.val = j := congrArg Subtype.val zj
          have bad := (lt_of_le_of_lt yu.symm.le (show y.val < z.val from strict)).trans_le zj'.le
          exact (notUJ bad).elim
      by_cases yv : y.val = v
      · rcases atMaxFrom z zNotMin with zi | zj
        · have zi' : z.val = i := congrArg Subtype.val zi
          have bad := (lt_of_le_of_lt yv.symm.le (show y.val < z.val from strict)).trans_le zi'.le
          exact (notVI bad).elim
        · rw [zj]
          simp [grow, yu, yv, jD, ju, jv, vu]
      · simpa only [grow, if_neg yu, if_neg yv] using yz.trans (raise z)
    · exact le_rfl⟩
  have center (z : D) : pD ≤ grow z := by
    by_cases zm : IsMin z.val
    · rcases one_of_three_minima fewMinima pm um vm zm up.symm vp.symm uv with zp | zu | zv
      · rw [show z = pD from Subtype.ext zp]
        simp [grow, pD, up.symm, vp.symm]
      · simp [grow, zu]
        exact pi.le
      · have ne : z.val ≠ u := fun eq => uv (eq.symm.trans zv)
        simp [grow, zv, ne, vu]
        exact pj.le
    · rcases atMaxFrom z zm with zi | zj
      · rw [zi]
        simp [grow, iD, iu, iv]
        exact pi.le
      · rw [zj]
        simp [grow, jD, ju, jv]
        exact pj.le
  have upHom := lowerSet_homotopic_of_pointwise_le (OrderHom.id : D →o D) f raise
  have downHom := lowerSet_homotopic_of_pointwise_le (OrderHom.const D pD) f center
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨WithLowerSet.toLowerSet pD, by
    simpa only [WithLowerSet.map_id] using! upHom.trans downHom.symm⟩

/-- Two middle points and three minima at tight ordinary category leave no
maximal pair that a source categorical chart can collect. -/
theorem two_maxima_separated_of_weakDeletion_retract_three_minima_two_middle
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C]
    (diagram : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    (core : NoBeat C) (fewMinima : (minima C).card ≤ 3) (fewMiddle : (middle C).card ≤ 2)
    (noIsolated : ∀ y : C, ¬ (IsMin y ∧ IsMax y))
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {i j : C} (im : IsMiddle i) (jm : IsMiddle j) (ij : i ≠ j)
    {a b : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (diagram.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (diagram.toSource b) ∈ U) :
    ¬ IsCategoricalOpen U := by
  classical
  have only {z : C} (zm : IsMiddle z) : z = i ∨ z = j := allMiddleEq fewMiddle im jm zm ij
  have noTetra {p q r s : C} (pq : p < q) (qr : q < r) (rs : r < s) : False :=
    middle_incomparable_of_three_minima_two_middle core fewMinima fewMiddle
      ⟨fun m => m.not_lt pq, fun m => m.not_lt qr⟩
      ⟨fun m => m.not_lt qr, fun m => m.not_lt rs⟩ qr
  have amB : ¬ a ≤ b := fun ab' => ab (le_antisymm ab' (am ab'))
  have bmA : ¬ b ≤ a := fun ba => ab (le_antisymm (bm ba) ba)
  have lowerStr (y : C) (ya : y ≤ a) (yb : y ≤ b) : y < a ∧ y < b :=
    ⟨lt_of_le_of_ne ya (fun h => amB (h ▸ yb)), lt_of_le_of_ne yb (fun h => bmA (h ▸ ya))⟩
  have positive : 0 < (maxima C).card := Finset.card_pos.mpr ⟨a, mem_maxima.mpr am⟩
  have merge (contract : ContractibleSpace (WithLowerSet {z : C // z ≤ a ∨ z ≤ b})) : False :=
    ordinary.2 _ (by omega) (hasCategoricalOpenCover_one_fewer_than_maxima_of_pair am bm ab contract)
  have free {m y r : C} (outside : ¬ r ≤ m) (all : ∀ z < y, IsMiddle z → z = m)
      (z : C) : ¬ (r < z ∧ z < y) := by
    rintro ⟨rz, zy⟩
    have eq := all z zy ⟨fun mn => mn.not_lt rz, fun mx => mx.not_lt zy⟩
    exact outside (eq ▸ rz.le)
  have soleI {y : C} (no : ¬ j < y) (z : C) (zy : z < y) (zm : IsMiddle z) :
      z = i := (only zm).resolve_right fun eq => no (eq ▸ zy)
  have soleJ {y : C} (no : ¬ i < y) (z : C) (zy : z < y) (zm : IsMiddle z) :
      z = j := (only zm).resolve_left fun eq => no (eq ▸ zy)
  have minAbove {m y : C} (mm : IsMiddle m) (my : m < y)
      (all : ∀ z < y, IsMiddle z → z = m) :
      (∃ r, IsMin r ∧ r < y ∧ ¬ r ≤ m) ∧ ∀ p, IsMin p → p < y := by
    obtain ⟨r, ry, gap⟩ : ∃ r : C, r < y ∧ ¬ r ≤ m := by
      by_contra! no
      exact (core y).2 ⟨m, my, no⟩
    have rm : IsMin r := Classical.byContradiction fun no =>
      gap (all r ry ⟨no, fun max => max.not_lt ry⟩).le
    obtain ⟨u, v, uv, um, vm, umid, vmid⟩ := exists_two_minima_below core mm.1
    refine ⟨⟨r, rm, ry, gap⟩, fun p pm => ?_⟩
    have ur : u ≠ r := fun eq => gap (eq ▸ umid.le)
    have vr : v ≠ r := fun eq => gap (eq ▸ vmid.le)
    rcases one_of_three_minima fewMinima um vm rm pm uv ur vr with rfl | rfl | rfl
    · exact umid.trans my
    · exact vmid.trans my
    · exact ry
  have singleShared {m : C} (mm : IsMiddle m) (ma : m < a) (mb : m < b)
      (unique : ∀ z, IsMiddle z → z < a → z < b → z = m) :
      ∃ r, IsMin r ∧ r < a ∧ r < b ∧ ¬ r ≤ m := by
    apply Classical.byContradiction
    intro no
    have greatest (z : C) (za : z ≤ a) (zb : z ≤ b) : z ≤ m := by
      obtain ⟨za', zb'⟩ := lowerStr z za zb
      by_cases zm : IsMin z
      · exact Classical.byContradiction fun gap => no ⟨z, zm, za', zb', gap⟩
      · exact (unique z ⟨zm, fun max => max.not_lt za'⟩ za' zb').le
    exact merge (contractible_pair_union_of_greatest_common_lower ma.le mb.le greatest)
  have twoCommonMiddle
      (ia : i < a) (ib : i < b) (ja : j < a) (jb : j < b) : ¬ IsCategoricalOpen U := by
    obtain ⟨p, pm, pi, pj⟩ := common_minimum_of_at_most_three_minima core fewMinima im.1 jm.1
    by_cases more : ∃ q, IsMin q ∧ q < i ∧ q < j ∧ q ≠ p
    · obtain ⟨q, _, qi, qj, qp⟩ := more
      exact diagram.not_categoricalOpen_octahedron weak noTetra qp.symm ij ab pi pj qi qj ia ib ja jb ha hb
    · have contract := contractible_common_of_two_middle_one_shared_minimum core fewMinima fewMiddle
        im jm ij am ab ia ib ja jb pm pi pj (fun z zm zi zj =>
          Classical.byContradiction fun diff => more ⟨z, zm, zi, zj, diff⟩)
      exact (merge (contractible_pair_union_of_contractible_common_lower contract)).elim
  have oneCommonMiddle {m : C} (mm : IsMiddle m) (ma : m < a) (mb : m < b)
      (unique : ∀ z, IsMiddle z → z < a → z < b → z = m)
      (sole : (∀ z < a, IsMiddle z → z = m) ∨ (∀ z < b, IsMiddle z → z = m)) :
      ¬ IsCategoricalOpen U := by
    obtain ⟨r, rm, ra, rb, gap⟩ := singleShared mm ma mb unique
    obtain ⟨p, _, _, _, _, pM, _⟩ := exists_two_minima_below core mm.1
    have rp : r ≠ p := fun eq => gap (eq.symm ▸ pM.le)
    rcases sole with left | right
    · exact diagram.not_categoricalOpen_free_edge_rectangle weak rp ab rm am ra rb.le
        (pM.trans ma).le (pM.trans mb).le (free gap left) ha hb
    · exact diagram.not_categoricalOpen_free_edge_rectangle weak rp ab.symm rm bm rb ra.le
        (pM.trans mb).le (pM.trans ma).le (free gap right) hb ha
  have noCommonMiddle (no : ∀ z, IsMiddle z → ¬ (z < a ∧ z < b)) : ¬ IsCategoricalOpen U := by
    obtain ⟨p, q, pq, pm, qm, pa, pb, qa, qb⟩ :=
      shared_minima_of_ordinary_eq_maxima_of_no_common_middle core noIsolated fewMinima ordinary am bm ab no
    have free' {y : C} (none : ∀ z, IsMiddle z → ¬ z < y) (w : C) :
        ¬ (p < w ∧ w < y) := by
      rintro ⟨pw, wy⟩
      exact none w ⟨fun m => m.not_lt pw, fun m => m.not_lt wy⟩ wy
    by_cases aMid : i < a ∨ j < a
    · by_cases bMid : i < b ∨ j < b
      · rcases aMid with ia | ja
        · have nbI := fun ib => no i im ⟨ia, ib⟩
          have jb := bMid.resolve_left nbI
          have naJ := fun ja => no j jm ⟨ja, jb⟩
          obtain ⟨⟨r, rm, ra, gap⟩, _⟩ := minAbove im ia (soleI naJ)
          have minsB := (minAbove jm jb (soleJ nbI)).2
          obtain ⟨s, _, _, sm, _, sM, _⟩ := exists_two_minima_below core im.1
          have rs : r ≠ s := fun eq => gap (eq.symm ▸ sM.le)
          exact diagram.not_categoricalOpen_free_edge_rectangle weak rs ab rm am
            ra (minsB r rm).le (sM.trans ia).le (minsB s sm).le (free gap (soleI naJ)) ha hb
        · have nbJ := fun jb => no j jm ⟨ja, jb⟩
          have ib := bMid.resolve_right nbJ
          have naI := fun ia => no i im ⟨ia, ib⟩
          obtain ⟨⟨r, rm, ra, gap⟩, _⟩ := minAbove jm ja (soleJ naI)
          have minsB := (minAbove im ib (soleI nbJ)).2
          obtain ⟨s, _, _, sm, _, sM, _⟩ := exists_two_minima_below core jm.1
          have rs : r ≠ s := fun eq => gap (eq.symm ▸ sM.le)
          exact diagram.not_categoricalOpen_free_edge_rectangle weak rs ab rm am
            ra (minsB r rm).le (sM.trans ja).le (minsB s sm).le (free gap (soleJ naI)) ha hb
      · have none (z : C) (zm : IsMiddle z) (edge : z < b) : False :=
          (only zm).elim (fun eq => bMid (Or.inl (eq ▸ edge))) (fun eq => bMid (Or.inr (eq ▸ edge)))
        exact diagram.not_categoricalOpen_free_edge_rectangle weak pq ab.symm pm bm
          pb pa.le qb.le qa.le (free' none) hb ha
    · have none (z : C) (zm : IsMiddle z) (edge : z < a) : False :=
        (only zm).elim (fun eq => aMid (Or.inl (eq ▸ edge))) (fun eq => aMid (Or.inr (eq ▸ edge)))
      exact diagram.not_categoricalOpen_free_edge_rectangle weak pq ab pm am
        pa pb.le qa.le qb.le (free' none) ha hb
  by_cases iShared : i < a ∧ i < b
  · by_cases jShared : j < a ∧ j < b
    · exact twoCommonMiddle iShared.1 iShared.2 jShared.1 jShared.2
    · have unique (z : C) (zm : IsMiddle z) (za : z < a) (zb : z < b) : z = i :=
        (only zm).resolve_right fun eq => jShared ⟨eq ▸ za, eq ▸ zb⟩
      by_cases ja : j < a
      · exact oneCommonMiddle im iShared.1 iShared.2 unique
          (Or.inr (soleI (fun jb => jShared ⟨ja, jb⟩)))
      · exact oneCommonMiddle im iShared.1 iShared.2 unique (Or.inl (soleI ja))
  · by_cases jShared : j < a ∧ j < b
    · have unique (z : C) (zm : IsMiddle z) (za : z < a) (zb : z < b) : z = j :=
        (only zm).resolve_left fun eq => iShared ⟨eq ▸ za, eq ▸ zb⟩
      by_cases ia : i < a
      · exact oneCommonMiddle jm jShared.1 jShared.2 unique
          (Or.inr (soleJ (fun ib => iShared ⟨ia, ib⟩)))
      · exact oneCommonMiddle jm jShared.1 jShared.2 unique (Or.inl (soleJ ia))
    · exact noCommonMiddle fun z zm both =>
        (only zm).elim (fun eq => iShared (eq ▸ both)) (fun eq => jShared (eq ▸ both))

end FiniteTopology
