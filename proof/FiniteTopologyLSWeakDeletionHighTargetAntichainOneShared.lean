module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetAntichainBridges
public import FiniteTopologyLSWeakDeletionHighTargetAntichainNoShared
public import FiniteTopologyLSWeakDeletionHighTargetAntichainSplitCycle
public import FiniteTopologyLSWeakDeletionHighTargetCommonContractible
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddle
public import FiniteTopologyLSWeakDeletionHighTargetPairChartMerge
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyObstructionStructure
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

set_option maxHeartbeats 1000000 in
theorem two_maxima_separated_of_weakDeletion_three_middle_one_shared
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (fewMinima : (minima C).card ≤ 3) (fewMiddle : (middle C).card ≤ 3)
    (anti : ∀ {u v : C}, IsMiddle u → IsMiddle v → ¬ u < v)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b m : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    (mm : IsMiddle m) (ma : m < a) (mb : m < b)
    (only : ∀ {z : C}, IsMiddle z → z < a → z < b → z = m)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  have strictPair {A B z : C} (AM : IsMax A) (BM : IsMax B) (AB : A ≠ B)
      (zA : z ≤ A) (zB : z ≤ B) : z < A ∧ z < B :=
    ⟨lt_of_le_of_ne zA (fun eq => AB (le_antisymm (eq ▸ zB) (AM (eq ▸ zB)))),
      lt_of_le_of_ne zB (fun eq => AB (le_antisymm (BM (eq ▸ zA)) (eq ▸ zA)))⟩
  have out : ∃ r, IsMin r ∧ r < a ∧ r < b ∧ ¬ r ≤ m := by
    apply Classical.byContradiction
    intro absent
    have greatest (z : C) (za : z ≤ a) (zb : z ≤ b) : z ≤ m := by
      obtain ⟨za',zb'⟩ := strictPair am bm ab za zb
      by_cases zm : IsMin z
      · exact Classical.byContradiction fun gap => absent ⟨z,zm,za',zb',gap⟩
      · exact (only ⟨zm,fun h => h.not_lt za'⟩ za' zb').le
    have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair am bm ab
      (contractible_pair_union_of_greatest_common_lower ma.le mb.le greatest)
    have pos : 0 < (maxima C).card := Finset.card_pos.mpr ⟨a,mem_maxima.mpr am⟩
    exact ordinary.2 _ (by omega) cover
  obtain ⟨r,rm,ra,rb,rM⟩ := out
  obtain ⟨p,q,pq,pm,qm,pM,qM⟩ := exists_two_minima_below core mm.1
  have pr : p ≠ r := fun eq => rM (eq ▸ pM.le)
  have qr : q ≠ r := fun eq => rM (eq ▸ qM.le)
  have minList {z : C} (zm : IsMin z) : z = p ∨ z = q ∨ z = r :=
    one_of_three_minima fewMinima pm qm rm zm pq pr qr
  by_cases freeA : ∀ z, ¬ (r < z ∧ z < a)
  · exact d.not_categoricalOpen_free_edge_rectangle weak pr.symm ab rm am ra rb.le
      (pM.trans ma).le (pM.trans mb).le freeA ha hb
  by_cases freeB : ∀ z, ¬ (r < z ∧ z < b)
  · exact d.not_categoricalOpen_free_edge_rectangle weak pr.symm ab.symm rm bm rb ra.le
      (pM.trans mb).le (pM.trans ma).le freeB hb ha
  push_neg at freeA freeB
  obtain ⟨i,rI,ia⟩ := freeA
  obtain ⟨j,rJ,jb⟩ := freeB
  have im : IsMiddle i := ⟨fun h => h.not_lt rI,fun h => h.not_lt ia⟩
  have jm : IsMiddle j := ⟨fun h => h.not_lt rJ,fun h => h.not_lt jb⟩
  have mi : m ≠ i := fun eq => rM (eq.symm ▸ rI.le)
  have mj : m ≠ j := fun eq => rM (eq.symm ▸ rJ.le)
  have ij : i ≠ j := fun eq => mi (only im ia (eq.symm ▸ jb)).symm
  have notJA : ¬ j < a := fun ja => mj (only jm ja jb).symm
  have notIB : ¬ i < b := fun ib => mi (only im ia ib).symm
  have midList {z : C} (zm : IsMiddle z) : z = m ∨ z = i ∨ z = j :=
    one_of_three_middle fewMiddle mm im jm mi mj ij zm
  have common (z : C) (za : z ≤ a) (zb : z ≤ b) : z ≤ m ∨ z = r := by
    by_cases zm : IsMin z
    · rcases minList zm with zp | zq | zr
      · exact Or.inl (zp.symm ▸ pM.le)
      · exact Or.inl (zq.symm ▸ qM.le)
      · exact Or.inr zr
    · obtain ⟨za',zb'⟩ := strictPair am bm ab za zb
      exact Or.inl (only ⟨zm,fun h => h.not_lt za'⟩ za' zb').le
  by_cases bridge : ∃ t : C, i ≤ t ∧ j ≤ t
  · obtain ⟨t,it,jt⟩ := bridge
    have meet {s : C} (sM : s ≤ m) (sI : s ≤ i) (sJ : s ≤ j) : False := by
      have categorical := isCategoricalOpen_pair_union_of_common_middle_and_isolated_minimum_bridge
        rm rM ma.le mb.le ra.le rb.le common sM sI sJ rI.le rJ.le ia.le jb.le it jt
      have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_categorical_pair am bm ab categorical
      have pos : 0 < (maxima C).card := Finset.card_pos.mpr ⟨a,mem_maxima.mpr am⟩
      exact ordinary.2 _ (by omega) cover
    have ordered {z : C} (zm : IsMiddle z) (rz : r < z) : p < z ∨ q < z := by
      obtain ⟨u,v,uv,um,vm,uz,vz⟩ := exists_two_minima_below core zm.1
      rcases minList um with up | uq | ur
      · exact Or.inl (up ▸ uz)
      · exact Or.inr (uq ▸ uz)
      · rcases minList vm with vp | vq | vr
        · exact Or.inl (vp ▸ vz)
        · exact Or.inr (vq ▸ vz)
        · exact (uv (ur.trans vr.symm)).elim
    have different {P0 Q0 : C} (Pm : IsMin P0) (Qm : IsMin Q0)
        (PM : P0 < m) (QM : Q0 < m)
        (PI : P0 < i) (notQI : ¬Q0 < i) (notPJ : ¬P0 < j)
        (mins : ∀ {z : C}, IsMin z → z=P0 ∨ z=Q0 ∨ z=r) : ¬ IsCategoricalOpen U := by
      have noFull (w : C) (iw : i < w) (jw : j < w) (mw : m < w) : False := by
        have wm : IsMax w := Classical.byContradiction fun h =>
          anti im ⟨fun hmin => hmin.not_lt iw,h⟩ iw
        have aw : a ≠ w := fun eq => notJA (eq.symm ▸ jw)
        have commonOrder (z : C) : (z ≤ a ∧ z ≤ w) ↔ (z ≤ m ∨ z ≤ i) := by
          constructor
          · rintro ⟨za,zw⟩
            by_cases zMin : IsMin z
            · rcases mins zMin with zp | zq | zr
              · exact Or.inl (zp.symm ▸ PM.le)
              · exact Or.inl (zq.symm ▸ QM.le)
              · exact Or.inr (zr.symm ▸ rI.le)
            · have za' := (strictPair am wm aw za zw).1
              rcases midList ⟨zMin,fun h => h.not_lt za'⟩ with eq | eq | eq
              · exact Or.inl eq.le
              · exact Or.inr eq.le
              · exact (notJA (eq ▸ za')).elim
          · intro side
            exact side.elim (fun zm => ⟨zm.trans ma.le,zm.trans mw.le⟩)
              (fun zi => ⟨zi.trans ia.le,zi.trans iw.le⟩)
        have greatest (z : C) (zm : z ≤ m) (zi : z ≤ i) : z ≤ P0 := by
          by_cases zMin : IsMin z
          · rcases mins zMin with zp | zq | zr
            · exact zp.le
            · have QI : Q0 ≤ i := zq ▸ zi
              exact (notQI (lt_of_le_of_ne QI (fun eq => im.1 (eq ▸ Qm)))).elim
            · exact (rM (zr ▸ zm)).elim
          · have neq : z ≠ m := fun eq =>
              anti mm im (lt_of_le_of_ne (eq ▸ zi) mi)
            have zm' := lt_of_le_of_ne zm neq
            exact (anti ⟨zMin,fun h => h.not_lt zm'⟩ mm zm').elim
        have combined : ContractibleSpace (WithLowerSet {z : C // z ≤ m ∨ z ≤ i}) :=
          contractible_pair_union_of_greatest_common_lower PM.le PI.le greatest
        let iso : {z : C // z ≤ a ∧ z ≤ w} ≃o {z : C // z ≤ m ∨ z ≤ i} :=
          { toFun := fun z => ⟨z.val,(commonOrder z.val).mp z.property⟩
            invFun := fun z => ⟨z.val,(commonOrder z.val).mpr z.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        have overlap := (lowerSetHomeomorph iso).contractibleSpace_iff.mpr combined
        have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair am wm aw
          (contractible_pair_union_of_contractible_common_lower overlap)
        have pos : 0 < (maxima C).card := Finset.card_pos.mpr ⟨a,mem_maxima.mpr am⟩
        exact ordinary.2 _ (by omega) cover
      exact d.not_categoricalOpen_three_distinct_support_rectangle weak Pm Qm rm
        PM QM (fun rm => rM rm.le) PI rI notQI rJ notPJ mm im jm
        mins midList anti noFull bm ma mb ia jb notJA notIB ha hb
    rcases ordered im rI with pI | qI
    · have notPJ : ¬ p < j := fun h => meet pM.le pI.le h.le
      have qJ := (ordered jm rJ).resolve_left notPJ
      have notQI : ¬ q < i := fun h => meet qM.le h.le qJ.le
      exact different pm qm pM qM pI notQI notPJ minList
    · have notQJ : ¬ q < j := fun h => meet qM.le qI.le h.le
      have pJ := (ordered jm rJ).resolve_right notQJ
      have notPI : ¬ p < i := fun h => meet pM.le h.le pJ.le
      have swizzle {z : C} (zm : IsMin z) : z = q ∨ z = p ∨ z = r := by
        rcases minList zm with eq | eq | eq
        · exact Or.inr (Or.inl eq)
        · exact Or.inl eq
        · exact Or.inr (Or.inr eq)
      exact different qm pm qM pM qI notPI notQJ swizzle
  · have keep {y z : C} (ry : r < y) (yz : y < z) : i ≤ y ↔ i ≤ z := by
      refine ⟨fun iy => iy.trans yz.le, fun iz => ?_⟩
      have ym : IsMiddle y := ⟨fun h => h.not_lt ry,fun h => h.not_lt yz⟩
      rcases midList ym with eq | eq | eq
      · exact (rM (eq ▸ ry.le)).elim
      · exact eq.ge
      · exact (bridge ⟨z,iz,eq ▸ yz.le⟩).elim
    have notIB' : ¬ i ≤ b := fun h => notIB
      (lt_of_le_of_ne h (fun eq => im.2 (eq.symm ▸ bm)))
    exact d.not_categoricalOpen_minimum_upper_partition weak pr.symm rm ra rb
      (pM.trans ma).le (pM.trans mb).le (i ≤ ·) ia.le notIB' keep ha hb

end FiniteTopology
