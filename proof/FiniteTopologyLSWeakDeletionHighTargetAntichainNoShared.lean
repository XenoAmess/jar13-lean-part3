module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSWeakDeletionHighTargetAntichainBridges
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddle
public import FiniteTopologyLSWeakDeletionHighTargetPairChartMerge
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddleLambda
public import FiniteTopologyLSWeakDeletionHighTargetTwoMinimumPairs
public import FiniteTopologyObstructionStructure
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

theorem one_of_three_middle
    {C : Type v} [PartialOrder C] [Fintype C] (fewMiddle : (middle C).card ≤ 3)
    {m i j : C} (mm : IsMiddle m) (im : IsMiddle i) (jm : IsMiddle j)
    (mi : m ≠ i) (mj : m ≠ j) (ij : i ≠ j) {z : C} (zm : IsMiddle z) :
    z = m ∨ z = i ∨ z = j := by
  classical
  have sub : ({m,i,j} : Finset C) ⊆ middle C := by
    intro x inside
    simp only [Finset.mem_insert, Finset.mem_singleton] at inside
    rcases inside with rfl | rfl | rfl
    · exact mem_middle.mpr mm
    · exact mem_middle.mpr im
    · exact mem_middle.mpr jm
  have three : ({m,i,j} : Finset C).card = 3 := by simp [mi,mj,ij]
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have inside := mem_middle.mpr zm
  rw [← eq] at inside
  simpa only [Finset.mem_insert, Finset.mem_singleton] using inside

set_option maxHeartbeats 1000000 in
private theorem separated_of_one_tip_with_singleton_disjoint_support
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (fewMinima : (minima C).card ≤ 3) (fewMiddle : (middle C).card ≤ 3)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b m : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    (mm : IsMiddle m) (ma : m < a) (notB : ¬ m < b)
    (onlyA : ∀ {z : C}, IsMiddle z → z < a → z = m)
    (someB : ∃ z, IsMiddle z ∧ z < b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  have competing {x y : C} (xy : x < y) : ∃ z : C, z < y ∧ ¬ z ≤ x := by
    by_contra! greatest
    exact (core y).2 ⟨x,xy,greatest⟩
  obtain ⟨p,q,pq,pm,qm,pM,qM⟩ := exists_two_minima_below core mm.1
  obtain ⟨r,ra,rM⟩ := competing ma
  have rm : IsMin r := Classical.byContradiction fun notMin =>
    rM (onlyA ⟨notMin, fun h => h.not_lt ra⟩ ra).le
  have pr : p ≠ r := fun eq => rM (eq ▸ pM.le)
  have qr : q ≠ r := fun eq => rM (eq ▸ qM.le)
  have minList {z : C} (zm : IsMin z) : z = p ∨ z = q ∨ z = r :=
    one_of_three_minima fewMinima pm qm rm zm pq pr qr
  have freeR (z : C) : ¬ (r < z ∧ z < a) := by
    rintro ⟨rz,za⟩
    exact rM (onlyA ⟨fun h => h.not_lt rz,fun h => h.not_lt za⟩ za ▸ rz.le)
  by_cases rb : r < b
  · obtain ⟨v,w,vw,vm,wm,vb,wb⟩ := exists_two_minima_below core (fun h => h.not_lt rb)
    obtain ⟨z,zm,zb,zr⟩ : ∃ z, IsMin z ∧ z < b ∧ z ≠ r := by
      by_cases vr : v = r
      · exact ⟨w,wm,wb,fun wr => vw (vr.trans wr.symm)⟩
      · exact ⟨v,vm,vb,vr⟩
    have za : z < a := by
      rcases minList zm with zp | zq | zr'
      · exact zp.symm ▸ pM.trans ma
      · exact zq.symm ▸ qM.trans ma
      · exact (zr zr').elim
    exact d.not_categoricalOpen_free_edge_rectangle weak zr.symm ab rm am
      ra rb.le za.le zb.le freeR ha hb
  have both {y : C} (yn : ¬ IsMin y) (noR : ¬ r < y) : p < y ∧ q < y := by
    obtain ⟨v,w,vw,vm,wm,vy,wy⟩ := exists_two_minima_below core yn
    rcases minList vm with vp | vq | vr
    · rcases minList wm with wp | wq | wr
      · exact (vw (vp.trans wp.symm)).elim
      · exact ⟨vp ▸ vy,wq ▸ wy⟩
      · exact (noR (wr ▸ wy)).elim
    · rcases minList wm with wp | wq | wr
      · exact ⟨wp ▸ wy,vq ▸ vy⟩
      · exact (vw (vq.trans wq.symm)).elim
      · exact (noR (wr ▸ wy)).elim
    · exact (noR (vr ▸ vy)).elim
  obtain ⟨i,im,ib⟩ := someB
  have ipq := both im.1 (fun ri => rb (ri.trans ib))
  obtain ⟨j,jb,ji⟩ := competing ib
  have jm : IsMiddle j := by
    refine ⟨?_, fun h => h.not_lt jb⟩
    intro jMin
    rcases minList jMin with jp | jq | jr
    · exact ji (jp.symm ▸ ipq.1.le)
    · exact ji (jq.symm ▸ ipq.2.le)
    · exact rb (jr ▸ jb)
  have jpq := both jm.1 (fun rj => rb (rj.trans jb))
  have mi : m ≠ i := fun eq => notB (eq.symm ▸ ib)
  have mj : m ≠ j := fun eq => notB (eq.symm ▸ jb)
  have ij : i ≠ j := fun eq => ji eq.ge
  have allMiddle {z : C} (zm : IsMiddle z) : z = m ∨ z = i ∨ z = j :=
    one_of_three_middle fewMiddle mm im jm mi mj ij zm
  have commonList (z : {z : C // z ≤ a ∧ z ≤ b}) : z.val = p ∨ z.val = q := by
    have za : z.val < a := lt_of_le_of_ne z.property.1
      (fun eq => ab (le_antisymm (eq ▸ z.property.2) (am (eq ▸ z.property.2))))
    have zb : z.val < b := lt_of_le_of_ne z.property.2
      (fun eq => ab (le_antisymm (bm (eq ▸ z.property.1)) (eq ▸ z.property.1)))
    by_cases zm : IsMin z.val
    · rcases minList zm with zp | zq | zr
      · exact Or.inl zp
      · exact Or.inr zq
      · exact (rb (zr ▸ zb)).elim
    · have Zm := onlyA ⟨zm,fun h => h.not_lt za⟩ za
      exact (notB (Zm ▸ zb)).elim
  have noBridge {k t : C} (kb : k ≤ b) (pk : p ≤ k) (qk : q ≤ k)
      (mt : m ≤ t) (kt : k ≤ t) : False := by
    let g : {z : C // z ≤ a ∧ z ≤ b} →o C := ⟨Subtype.val,fun _ _ h => h⟩
    have beneathM (z : {z : C // z ≤ a ∧ z ≤ b}) : g z ≤ m := by
      change z.val ≤ m
      rcases commonList z with zp | zq
      · exact zp.symm ▸ pM.le
      · exact zq.symm ▸ qM.le
    have beneathK (z : {z : C // z ≤ a ∧ z ≤ b}) : g z ≤ k := by
      change z.val ≤ k
      rcases commonList z with zp | zq
      · exact zp.symm ▸ pk
      · exact zq.symm ▸ qk
    have merge := isCategoricalOpen_pair_union_of_common_lower_deformation_bridge
      g g (fun _ => le_rfl) le_rfl (fun z => z.property.1) (fun z => z.property.2)
      beneathM beneathK ma.le kb mt kt
    have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_categorical_pair am bm ab merge
    have positive : 0 < (maxima C).card := Finset.card_pos.mpr ⟨a, mem_maxima.mpr am⟩
    exact ordinary.2 _ (by omega) cover
  have keep {y z : C} (yz : y < z) (yn : ¬ IsMin y) : m ≤ y ↔ m ≤ z := by
    refine ⟨fun h => h.trans yz.le, fun mz => ?_⟩
    have ym : IsMiddle y := ⟨yn,fun x => x.not_lt yz⟩
    rcases allMiddle ym with eq | eq | eq
    · exact eq.ge
    · exact (noBridge ib.le ipq.1.le ipq.2.le mz (eq ▸ yz.le)).elim
    · exact (noBridge jb.le jpq.1.le jpq.2.le mz (eq ▸ yz.le)).elim
  have mb : ¬ m ≤ b := fun le => notB (lt_of_le_of_ne le (fun eq => mm.2 (eq.symm ▸ bm)))
  exact d.not_categoricalOpen_upper_partition weak pq pm (pM.trans ma).le (ipq.1.trans ib).le
    (qM.trans ma).le (ipq.2.trans ib).le (m ≤ ·) ma.le mb keep ha hb

set_option maxHeartbeats 800000 in
theorem two_maxima_separated_of_weakDeletion_three_middle_no_shared
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ z : C, ¬ (IsMin z ∧ IsMax z))
    (fewMinima : (minima C).card ≤ 3) (fewMiddle : (middle C).card ≤ 3)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    (disjoint : ∀ {z : C}, IsMiddle z → z < a → ¬ z < b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  let sup (y : C) := (middle C).filter (· < y)
  have inSup {z y : C} : z ∈ sup y ↔ IsMiddle z ∧ z < y := by simp [sup,mem_middle]
  by_cases someA : (sup a).Nonempty
  · by_cases someB : (sup b).Nonempty
    · have either : (sup a).card ≤ 1 ∨ (sup b).card ≤ 1 := by
        by_contra! large
        have empty : sup a ∩ sup b = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rintro ⟨z,mem⟩
          obtain ⟨za,zb⟩ := Finset.mem_inter.mp mem
          exact disjoint (inSup.mp za).1 (inSup.mp za).2 (inSup.mp zb).2
        have union : (sup a ∪ sup b).card ≤ 3 :=
          (Finset.card_le_card (Finset.union_subset
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans fewMiddle
        have sum := Finset.card_union_add_card_inter (sup a) (sup b)
        rw [empty,Finset.card_empty] at sum
        omega
      rcases either with oneA | oneB
      · obtain ⟨m,ma⟩ := someA
        exact separated_of_one_tip_with_singleton_disjoint_support d weak core fewMinima fewMiddle ordinary
          am bm ab (inSup.mp ma).1 (inSup.mp ma).2 (disjoint (inSup.mp ma).1 (inSup.mp ma).2)
          (fun zm za => Finset.card_le_one.mp oneA _ (inSup.mpr ⟨zm,za⟩) _ ma)
          (by simpa only [Finset.Nonempty,inSup] using someB) ha hb
      · obtain ⟨m,mb⟩ := someB
        exact separated_of_one_tip_with_singleton_disjoint_support d weak core fewMinima fewMiddle ordinary
          bm am ab.symm (inSup.mp mb).1 (inSup.mp mb).2 (fun ma =>
            disjoint (inSup.mp mb).1 ma (inSup.mp mb).2)
          (fun zm zb => Finset.card_le_one.mp oneB _ (inSup.mpr ⟨zm,zb⟩) _ mb)
          (by simpa only [Finset.Nonempty,inSup] using someA) hb ha
    · exact two_maxima_separated_of_no_middle_below_one_three_minima d weak core noIsolated fewMinima ordinary
        bm am ab.symm (fun zm zb => someB ⟨_,inSup.mpr ⟨zm,zb⟩⟩) hb ha
  · exact two_maxima_separated_of_no_middle_below_one_three_minima d weak core noIsolated fewMinima ordinary
      am bm ab (fun zm za => someA ⟨_,inSup.mpr ⟨zm,za⟩⟩) ha hb

end FiniteTopology
