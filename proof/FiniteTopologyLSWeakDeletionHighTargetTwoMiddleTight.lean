module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetCommonContractible
public import FiniteTopologyLSWeakDeletionHighTargetCutRectangle
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSWeakDeletionHighTargetPairChartMerge
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMinimaTwoMiddle
public import FiniteTopologyLSWeakDeletionHighTargetTwoBranchChart
public import FiniteTopologyObstructionStructure
public import FiniteTopologyOrderComponents
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

/-- If the only possible middle points are i and j, tight ordinary category
forces every maximal pair to remain separated in every weak-deletion source. -/
theorem WeakDeletionOrderRetract.two_maxima_separated_of_two_middle_tight
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C]
    (d : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x) (core : NoBeat C)
    (paths : ∀ y z : C, (comparabilitySetoid C).r y z)
    (few : (middle C).card ≤ 2)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {i j : C} (im : IsMiddle i) (jm : IsMiddle j) (ij : i ≠ j)
    {a b : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) :
    ¬ IsCategoricalOpen U := by
  classical
  have mid {y : C} (ym : IsMiddle y) : y = i ∨ y = j := allMiddleEq few im jm ym ij
  have mid' {y : C} (ym : IsMiddle y) : y = j ∨ y = i := (mid ym).elim Or.inr Or.inl
  have lowerLt {y : C} (ya : y ≤ a) (yb : y ≤ b) : y < a ∧ y < b := by
    refine ⟨lt_of_le_of_ne ya ?_, lt_of_le_of_ne yb ?_⟩
    · intro eq
      exact ab (le_antisymm (eq ▸ yb) (am (eq ▸ yb)))
    · intro eq
      exact ab (le_antisymm (bm (eq ▸ ya)) (eq ▸ ya))
  have strictBelow {y z : C} (zy : z < y) (zn : ¬ IsMin z) : IsMiddle z :=
    ⟨zn, fun h => h.not_lt zy⟩
  have positive : 0 < (maxima C).card := Finset.card_pos.mpr ⟨a, mem_maxima.mpr am⟩
  have merged (chart : IsCategoricalOpen {z : WithLowerSet C | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b}) :
      False :=
    ordinary.2 _ (by omega) (hasCategoricalOpenCover_one_fewer_than_maxima_of_categorical_pair am bm ab chart)
  have mergedContractible
      (contractible : ContractibleSpace (WithLowerSet {z : C // z ≤ a ∨ z ≤ b})) : False :=
    ordinary.2 _ (by omega)
      (hasCategoricalOpenCover_one_fewer_than_maxima_of_pair am bm ab contractible)
  have noGreatest {y : C} (ya : y ≤ a) (yb : y ≤ b)
      (greatest : ∀ z : C, z ≤ a → z ≤ b → z ≤ y) : False :=
    mergedContractible (contractible_pair_union_of_greatest_common_lower ya yb greatest)
  have twoCommon : ∃ p q : C, p ≠ q ∧ p ≤ a ∧ p ≤ b ∧ q ≤ a ∧ q ≤ b := by
    obtain ⟨p, pa, pb⟩ : ∃ p : C, p ≤ a ∧ p ≤ b := by
      apply Classical.byContradiction
      intro none
      exact merged (isCategoricalOpen_pair_union_of_disjoint_lower (paths b a)
        (fun z za zb => none ⟨z, za, zb⟩))
    obtain ⟨q, qa, qb, qp⟩ : ∃ q : C, q ≤ a ∧ q ≤ b ∧ q ≠ p := by
      apply Classical.byContradiction
      intro none
      exact noGreatest pa pb (fun z za zb =>
        (Classical.byContradiction (fun ne => none ⟨z, za, zb, ne⟩) : z = p).le)
    exact ⟨p, q, qp.symm, pa, pb, qa, qb⟩
  have free {p t : C} (ni : ¬ (p < i ∧ i < t)) (nj : ¬ (p < j ∧ j < t))
      (y : C) : ¬ (p < y ∧ y < t) := by
    rintro ⟨py, yt⟩
    have ym : IsMiddle y := ⟨fun h => h.not_lt py, fun h => h.not_lt yt⟩
    rcases mid ym with rfl | rfl
    · exact ni ⟨py, yt⟩
    · exact nj ⟨py, yt⟩
  have oneShared {h k : C} (hm : IsMiddle h)
      (hka : ∀ {y : C}, IsMiddle y → y = h ∨ y = k)
      (ah : h < a) (bh : h < b)
      (onlyH : ∀ z : C, z < a → z < b → IsMiddle z → z = h)
      (notBoth : ¬ (k < a ∧ k < b)) : ¬ IsCategoricalOpen U := by
    obtain ⟨r, rm, ra, rb, rh⟩ : ∃ r : C, IsMin r ∧ r < a ∧ r < b ∧ ¬ r ≤ h := by
      apply Classical.byContradiction
      intro none
      apply noGreatest ah.le bh.le
      intro z za zb
      obtain ⟨za', zb'⟩ := lowerLt za zb
      by_cases zm : IsMin z
      · exact Classical.byContradiction (fun gap => none ⟨z, zm, za', zb', gap⟩)
      · exact (onlyH z za' zb' (strictBelow za' zm)).le
    obtain ⟨p, _, _, _, _, ph, _⟩ := exists_two_minima_below core hm.1
    have rp : r ≠ p := fun eq => rh (eq.symm ▸ ph.le)
    have onSide {t : C} (no : ¬ k < t) (y : C) : ¬ (r < y ∧ y < t) := by
      rintro ⟨ry, yt⟩
      rcases hka (strictBelow yt (fun m => m.not_lt ry)) with rfl | rfl
      · exact rh ry.le
      · exact no yt
    by_cases ka : k < a
    · exact d.not_categoricalOpen_free_edge_rectangle weak rp ab.symm rm bm rb ra.le
        (ph.trans bh).le (ph.trans ah).le (onSide (fun kb => notBoth ⟨ka, kb⟩)) hb ha
    · exact d.not_categoricalOpen_free_edge_rectangle weak rp ab rm am ra rb.le
        (ph.trans ah).le (ph.trans bh).le (onSide ka) ha hb
  by_cases bothI : i < a ∧ i < b
  · by_cases bothJ : j < a ∧ j < b
    · have comparable {h k : C} (km : IsMiddle k) (hk : h < k) (ka : k < a) (kb : k < b)
          (cover : ∀ {y : C}, IsMiddle y → y = h ∨ y = k) : ¬ IsCategoricalOpen U := by
        obtain ⟨r, rm, ra, rb, rk⟩ : ∃ r : C, IsMin r ∧ r < a ∧ r < b ∧ ¬ r ≤ k := by
          apply Classical.byContradiction
          intro none
          apply noGreatest ka.le kb.le
          intro z za zb
          obtain ⟨za', zb'⟩ := lowerLt za zb
          by_cases zm : IsMin z
          · exact Classical.byContradiction (fun gap => none ⟨z, zm, za', zb', gap⟩)
          · rcases cover (strictBelow za' zm) with rfl | rfl
            · exact hk.le
            · exact le_rfl
        obtain ⟨p, _, _, _, _, pk, _⟩ := exists_two_minima_below core km.1
        have rp : r ≠ p := fun eq => rk (eq.symm ▸ pk.le)
        refine d.not_categoricalOpen_free_edge_rectangle weak rp ab rm am ra rb.le
          (pk.trans ka).le (pk.trans kb).le ?_ ha hb
        intro y hy
        rcases cover (strictBelow hy.2 (fun m => m.not_lt hy.1)) with rfl | rfl
        · exact rk (hy.1.le.trans hk.le)
        · exact rk hy.1.le
      by_cases ijlt : i < j
      · exact comparable jm ijlt bothJ.1 bothJ.2 mid
      by_cases jilt : j < i
      · exact comparable im jilt bothI.1 bothI.2 mid'
      have iNotBelowJ : ¬ i ≤ j := fun le => ijlt (lt_of_le_of_ne le ij)
      have jNotBelowI : ¬ j ≤ i := fun le => jilt (lt_of_le_of_ne le ij.symm)
      have noTetra {p q r t : C} (pq : p < q) (qr : q < r) (rt : r < t) : False := by
        rcases mid (strictBelow qr (fun mn => mn.not_lt pq)) with qI | qJ <;>
          rcases mid (strictBelow rt (fun mn => mn.not_lt qr)) with rI | rJ
        · exact qr.ne (qI.trans rI.symm)
        · exact ijlt (qI ▸ rJ ▸ qr)
        · exact jilt (qJ ▸ rI ▸ qr)
        · exact qr.ne (qJ.trans rJ.symm)
      by_cases outsider : ∃ r : C, r ≤ a ∧ r ≤ b ∧ ¬ r ≤ i ∧ ¬ r ≤ j
      · obtain ⟨r, ra, rb, ri, rj⟩ := outsider
        obtain ⟨ra', rb'⟩ := lowerLt ra rb
        have rm : IsMin r := Classical.byContradiction (fun n =>
          (mid (strictBelow ra' n)).elim (fun h => ri h.le) (fun h => rj h.le))
        obtain ⟨p, _, _, _, _, pi, _⟩ := exists_two_minima_below core im.1
        have rp : r ≠ p := fun eq => ri (eq.symm ▸ pi.le)
        exact d.not_categoricalOpen_free_edge_rectangle weak rp ab rm am ra' rb
          (pi.trans bothI.1).le (pi.trans bothI.2).le
          (free (fun h => ri h.1.le) (fun h => rj h.1.le)) ha hb
      have covered {z : C} (za : z ≤ a) (zb : z ≤ b) : z ≤ i ∨ z ≤ j :=
        Classical.byContradiction (fun none => outsider
          ⟨z, za, zb, fun i => none (Or.inl i), fun j => none (Or.inr j)⟩)
      by_cases common : ∃ p : C, p ≤ i ∧ p ≤ j
      · obtain ⟨p, pi, pj⟩ := common
        by_cases other : ∃ q : C, q ≤ i ∧ q ≤ j ∧ q ≠ p
        · obtain ⟨q, qi, qj, qp⟩ := other
          have strictI {z : C} (zi : z ≤ i) (zj : z ≤ j) : z < i :=
            lt_of_le_of_ne zi (fun eq => iNotBelowJ (eq ▸ zj))
          have strictJ {z : C} (zi : z ≤ i) (zj : z ≤ j) : z < j :=
            lt_of_le_of_ne zj (fun eq => jNotBelowI (eq ▸ zi))
          exact d.not_categoricalOpen_octahedron weak noTetra qp.symm ij ab
            (strictI pi pj) (strictJ pi pj) (strictI qi qj) (strictJ qi qj)
            bothI.1 bothI.2 bothJ.1 bothJ.2 ha hb
        · let W := {z : C // z ≤ a ∧ z ≤ b}
          let e : {z : C // z ≤ i ∨ z ≤ j} ≃o W :=
            { toFun := fun z => ⟨z.val, z.property.elim
                (fun hi => ⟨hi.trans bothI.1.le, hi.trans bothI.2.le⟩)
                (fun hj => ⟨hj.trans bothJ.1.le, hj.trans bothJ.2.le⟩)⟩
              invFun := fun z => ⟨z.val, covered z.property.1 z.property.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          have centered := contractible_pair_union_of_greatest_common_lower pi pj
            (fun y yi yj => (Classical.byContradiction (fun ne => other ⟨y, yi, yj, ne⟩) : y = p).le)
          have cW : ContractibleSpace (WithLowerSet W) :=
            (lowerSetHomeomorph e).contractibleSpace_iff.mp centered
          exact (mergedContractible (contractible_pair_union_of_contractible_common_lower cW)).elim
      · exact d.not_categoricalOpen_rectangle_of_tip_cut weak am ab bothI.1.le bothI.2.le
          bothJ.1.le bothJ.2.le (· ≤ i) (not_le_of_gt bothI.1)
          (fun {s t} st ta => by
            rcases mid (strictBelow ta (fun mn => mn.not_lt st)) with rfl | rfl
            · simp [st.le]
            · exact iff_of_false (fun si => common ⟨s, si, st.le⟩) jNotBelowI)
          le_rfl jNotBelowI ha hb
    · exact oneShared im mid bothI.1 bothI.2
        (fun z za zb zm => (mid zm).resolve_right (fun eq => bothJ ⟨eq ▸ za, eq ▸ zb⟩)) bothJ
  · by_cases bothJ : j < a ∧ j < b
    · exact oneShared jm mid' bothJ.1 bothJ.2
        (fun z za zb zm => (mid' zm).resolve_right (fun eq => bothI ⟨eq ▸ za, eq ▸ zb⟩)) bothI
    · obtain ⟨p, q, pq, pa, pb, qa, qb⟩ := twoCommon
      obtain ⟨pa', pb'⟩ := lowerLt pa pb
      have commonMin {z : C} (za : z ≤ a) (zb : z ≤ b) : IsMin z := by
        obtain ⟨za', zb'⟩ := lowerLt za zb
        apply Classical.byContradiction
        intro n
        rcases mid (strictBelow za' n) with eq | eq
        · exact bothI ⟨eq ▸ za', eq ▸ zb'⟩
        · exact bothJ ⟨eq ▸ za', eq ▸ zb'⟩
      have pm := commonMin pa pb
      have mixed {h k s t : C} (hm : IsMiddle h)
          (st : s ≠ t) (sm : IsMax s) (tm : IsMax t)
          (hs : h < s) (kt : k < t) (ht : ¬ h < t) (ks : ¬ k < s)
          (cover : ∀ {y : C}, IsMiddle y → y = h ∨ y = k)
          (ps : p ≤ s) (pt : p ≤ t) (qs : q ≤ s) (qt : q ≤ t)
          (inclS : WithLowerSet.toLowerSet (d.toSource s) ∈ U)
          (inclT : WithLowerSet.toLowerSet (d.toSource t) ∈ U)
          (unordered : (s = a ∧ t = b) ∨ (s = b ∧ t = a)) : ¬ IsCategoricalOpen U := by
        have ltBoth {z : C} (zs : z ≤ s) (zt : z ≤ t) : z < s ∧ z < t := by
          rcases unordered with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact lowerLt zs zt
          · exact ⟨(lowerLt zt zs).2, (lowerLt zt zs).1⟩
        have noCross {z : C} (zs : z < s) (zt : z < t) : IsMin z := by
          apply Classical.byContradiction
          intro n
          rcases cover (strictBelow zs n) with eq | eq
          · exact ht (eq ▸ zt)
          · exact ks (eq ▸ zs)
        have split {r : C} (rc : IsMin r) (rs : r < s) (rt : r < t) (gap : ¬ r ≤ h)
            {o : C} (ro : r ≠ o) (os : o ≤ s) (ot : o ≤ t) : ¬ IsCategoricalOpen U := by
          exact d.not_categoricalOpen_free_edge_rectangle weak ro st rc sm rs rt.le os ot
            (fun y hy => (cover (strictBelow hy.2 (fun m => m.not_lt hy.1))).elim
              (fun eq => gap (eq ▸ hy.1.le)) (fun eq => ks (eq ▸ hy.2))) inclS inclT
        by_cases outsideH : ∃ r : C, r ≤ s ∧ r ≤ t ∧ ¬ r ≤ h
        · obtain ⟨r, rs, rt, gap⟩ := outsideH
          obtain ⟨rs', rt'⟩ := ltBoth rs rt
          by_cases rp : r = p
          · exact split (noCross rs' rt') rs' rt' gap (fun eq => pq (rp.symm.trans eq)) qs qt
          · exact split (noCross rs' rt') rs' rt' gap rp ps pt
        by_cases outsideK : ∃ r : C, r ≤ s ∧ r ≤ t ∧ ¬ r ≤ k
        · obtain ⟨r, rs, rt, gap⟩ := outsideK
          obtain ⟨rs', rt'⟩ := ltBoth rs rt
          have sep {o : C} (ro : r ≠ o) (os : o ≤ s) (ot : o ≤ t) : ¬ IsCategoricalOpen U :=
            d.not_categoricalOpen_free_edge_rectangle weak ro st.symm (noCross rs' rt') tm rt' rs ot os
              (fun y hy => (cover (strictBelow hy.2 (fun m => m.not_lt hy.1))).elim
                (fun eq => ht (eq ▸ hy.2)) (fun eq => gap (eq ▸ hy.1.le))) inclT inclS
          by_cases rp : r = p
          · exact sep (fun eq => pq (rp.symm.trans eq)) qs qt
          · exact sep rp ps pt
        have overlap (z : C) (zs : z ≤ s) (zt : z ≤ t) : z ≤ h ∧ z ≤ k :=
          ⟨Classical.byContradiction (fun gap => outsideH ⟨z, zs, zt, gap⟩),
            Classical.byContradiction (fun gap => outsideK ⟨z, zs, zt, gap⟩)⟩
        by_cases top : ∃ c : C, h ≤ c ∧ k ≤ c
        · obtain ⟨c, hc, kc⟩ := top
          rcases unordered with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (merged (isCategoricalOpen_pair_union_of_compatible_anchors hs.le kt.le hc kc overlap)).elim
          · exact (merged (isCategoricalOpen_pair_union_of_compatible_anchors kt.le hs.le kc hc
              (fun z za zb => ⟨(overlap z zb za).2, (overlap z zb za).1⟩))).elim
        have hp : ¬ h ≤ p := fun ph => hm.1 ((le_antisymm ph (pm ph)).symm ▸ pm)
        have notHT : ¬ h ≤ t := fun le => ht (lt_of_le_of_ne le (fun eq => hm.2 (eq.symm ▸ tm)))
        exact d.not_categoricalOpen_rectangle_of_base_cut weak pm pq ps pt qs qt (h ≤ ·) hp
          (fun {y z} py yz => by
            rcases cover (strictBelow yz (fun mn => mn.not_lt py)) with yh | yk
            · exact iff_of_true yh.symm.le (yh.symm.le.trans yz.le)
            · exact iff_of_false (fun hy => top ⟨y, hy, yk.symm.le⟩)
                (fun hz => top ⟨z, hz, yk.symm.le.trans yz.le⟩))
          hs.le notHT inclS inclT
      by_cases ia : i < a
      · have niB : ¬ i < b := fun ib => bothI ⟨ia, ib⟩
        by_cases jb : j < b
        · exact mixed im ab am bm ia jb niB (fun ja => bothJ ⟨ja, jb⟩)
            mid pa pb qa qb ha hb (Or.inl ⟨rfl, rfl⟩)
        · exact d.not_categoricalOpen_free_edge_rectangle weak pq ab.symm pm bm pb' pa qb qa
            (free (fun h => niB h.2) (fun h => jb h.2)) hb ha
      · by_cases ja : j < a
        · have njB : ¬ j < b := fun jb => bothJ ⟨ja, jb⟩
          by_cases ib : i < b
          · exact mixed jm ab am bm ja ib njB ia mid' pa pb qa qb ha hb (Or.inl ⟨rfl, rfl⟩)
          · exact d.not_categoricalOpen_free_edge_rectangle weak pq ab.symm pm bm pb' pa qb qa
              (free (fun h => ib h.2) (fun h => njB h.2)) hb ha
        · exact d.not_categoricalOpen_free_edge_rectangle weak pq ab pm am pa' pb qa qb
            (free (fun h => ia h.2) (fun h => ja h.2)) ha hb

end FiniteTopology
