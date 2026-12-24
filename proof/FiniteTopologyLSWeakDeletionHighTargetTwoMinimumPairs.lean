module

public import FiniteTopologyFacePoset
public import FiniteTopologyLS
public import FiniteTopologyLSCupSquare
public import FiniteTopologyLSSubdivisionCover
public import FiniteTopologyLSWeakDeletionHighTargetFourMiddleObstructions
public import FiniteTopologyLSWeakDeletionHighTargetPairChartMerge
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ContinuousMap ObstructionStructure

universe u v

/-- An upper-component indicator separates two maximal tips by a binary one
cocycle. The indicator may be given without constructing a graph object. -/
theorem WeakDeletionOrderRetract.not_categoricalOpen_upper_partition
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] (d : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    {p q a b : C} (pq : p ≠ q) (pm : IsMin p)
    (pa : p ≤ a) (pb : p ≤ b) (qa : q ≤ a) (qb : q ≤ b)
    (side : C → Prop) (aSide : side a) (bOther : ¬ side b)
    (keep : ∀ {y z : C}, y < z → ¬ IsMin y → (side y ↔ side z))
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  intro categorical
  let w (s t : C) : ZMod 2 := if s = p ∧ s ≠ t ∧ side t then 1 else 0
  have diag (z : C) : w z z = 0 := by simp [w]
  have cross {s t u : C} (st : s ≤ t) (tu : t ≤ u) : w s t + w t u = w s u := by
    by_cases es : s = t
    · subst t
      rw [diag, zero_add]
    by_cases et : t = u
    · subst u
      rw [diag, add_zero]
    have st' := lt_of_le_of_ne st es
    have tu' := lt_of_le_of_ne tu et
    have no : t ≠ p := fun eq => pm.not_lt (eq ▸ st')
    have same := keep tu' (fun m => m.not_lt st')
    simp [w, es, no, (st'.trans tu').ne, same]
  let c : BinaryOneCocycle C := ⟨w, fun {_ _ _} a b => cross a b⟩
  obtain ⟨ext, agrees⟩ := WeakDeletionOrderRetract.liftOne d weak c
  obtain ⟨pot, exactOn⟩ := ext.exact_on_categoricalOpen categorical
  have lower := IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1
  have hp := lower (d.toSource.monotone pa) ha
  have hq := lower (d.toSource.monotone qa) ha
  have ap := exactOn (d.toSource.monotone pa) hp ha
  have bp := exactOn (d.toSource.monotone pb) hp hb
  have aq := exactOn (d.toSource.monotone qa) hq ha
  have bq := exactOn (d.toSource.monotone qb) hq hb
  have np : p ≠ a := by
    intro eq
    have qp : q ≤ p := eq.symm ▸ qa
    exact pq (le_antisymm (pm qp) qp)
  simp [agrees, c, w, np, aSide, bOther, Ne.symm pq] at ap bp aq bq
  have zero (z : ZMod 2) : z + z = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have contradiction : (1 : ZMod 2) = 0 := by
    linear_combination ap + bp + aq + bq + zero (pot (d.toSource p)) +
      zero (pot (d.toSource q)) + zero (pot (d.toSource a)) + zero (pot (d.toSource b))
  exact one_ne_zero contradiction

/-- A disjoint pair of upper parts can be moved to any common upper
bound of one chosen point from each part while the minima remain fixed. -/
theorem isCategoricalOpen_pair_union_of_disjoint_upper_bridge
    {C : Type u} [PartialOrder C] [Finite C] {a b i j t : C}
    (allBelow : ∀ {p z : C}, IsMin p → ¬ IsMin z → p ≤ z)
    (disjoint : ∀ z : C, z ≤ a → z ≤ b → IsMin z)
    (an : ¬ IsMin a) (bn : ¬ IsMin b) (inm : ¬ IsMin i) (jnm : ¬ IsMin j)
    (ia : i ≤ a) (jb : j ≤ b) (it : i ≤ t) (jt : j ≤ t) :
    IsCategoricalOpen {z : WithLowerSet C | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b} := by
  classical
  let U : Set (WithLowerSet C) := {z : WithLowerSet C | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b}
  letI : PartialOrder (WithLowerSet C) := inferInstanceAs (PartialOrder C)
  letI : Finite (WithLowerSet C) := Finite.of_equiv C WithLowerSet.toLowerSet
  let f : U →o C := ⟨fun y => y.val.ofLowerSet, fun _ _ h => h⟩
  have tn : ¬ IsMin t := fun m => inm (m.mono it)
  let image (r s : C) (z : U) : C := if IsMin z.val.ofLowerSet then z.val.ofLowerSet
    else if z.val.ofLowerSet ≤ a then r else s
  let move (r s : C) (rn : ¬ IsMin r) (sn : ¬ IsMin s) : U →o C :=
    ⟨image r s, by
      intro y z yz
      let Y : C := y.val.ofLowerSet
      let Z : C := z.val.ofLowerSet
      have h : Y ≤ Z := yz
      change image r s y ≤ image r s z
      by_cases zm : IsMin Z
      · have ym := zm.mono h
        simpa only [image, if_pos (show IsMin y.val.ofLowerSet from ym),
          if_pos (show IsMin z.val.ofLowerSet from zm)] using h
      by_cases ym : IsMin Y
      · by_cases za : Z ≤ a
        · simpa [image, show IsMin y.val.ofLowerSet from ym, show ¬ IsMin z.val.ofLowerSet from zm,
                  show z.val.ofLowerSet ≤ a from za] using allBelow ym rn
        · simpa [image, show IsMin y.val.ofLowerSet from ym, show ¬ IsMin z.val.ofLowerSet from zm,
                  show ¬ z.val.ofLowerSet ≤ a from za] using allBelow ym sn
      have same : Y ≤ a ↔ Z ≤ a := by
        constructor
        · intro ya
          exact z.property.resolve_right (fun zb => ym (disjoint Y ya (h.trans zb)))
        · exact h.trans
      simp [image, show ¬ IsMin y.val.ofLowerSet from ym, show ¬ IsMin z.val.ofLowerSet from zm,
        show y.val.ofLowerSet ≤ a ↔ z.val.ofLowerSet ≤ a from same]⟩
  have rise : f ≤ move a b an bn := by
    intro z
    change z.val.ofLowerSet ≤ image a b z
    by_cases zm : IsMin z.val.ofLowerSet
    · simp [image, zm]
    by_cases za : z.val.ofLowerSet ≤ a
    · simp [image, zm, za]
    · simpa [image, zm, za] using z.property.resolve_left za
  have move_le {r s R S : C} {rn sn Rn Sn}
      (rLe : r ≤ R) (sLe : s ≤ S) : move r s rn sn ≤ move R S Rn Sn := by
    intro z
    change image r s z ≤ image R S z
    by_cases zm : IsMin z.val.ofLowerSet
    · simp [image, zm]
    by_cases za : z.val.ofLowerSet ≤ a
    · simpa [image, zm, za] using rLe
    · simpa [image, zm, za] using sLe
  have stepBack : move i j inm jnm ≤ move a b an bn := move_le (rn := inm) (sn := jnm) (Rn := an) (Sn := bn) ia jb
  have bridge : move i j inm jnm ≤ move t t tn tn := move_le (rn := inm) (sn := jnm) (Rn := tn) (Sn := tn) it jt
  have last : move t t tn tn ≤ OrderHom.const U t := by
    intro z
    change image t t z ≤ t
    by_cases zm : IsMin z.val.ofLowerSet
    · simpa [image, zm] using allBelow zm tn
    · simp [image, zm]
  have hom := (lowerSet_homotopic_of_pointwise_le _ _ rise).trans
    ((lowerSet_homotopic_of_pointwise_le _ _ stepBack).symm.trans
    ((lowerSet_homotopic_of_pointwise_le _ _ bridge).trans
    (lowerSet_homotopic_of_pointwise_le _ _ last)))
  exact ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr (fun _ _ h mem => mem.imp h.trans h.trans),
    WithLowerSet.toLowerSet t, (Homotopic.refl (liftLowerSubspace U)).hcomp hom⟩

end FiniteTopology
