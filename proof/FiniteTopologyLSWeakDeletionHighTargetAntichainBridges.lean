module

public import FiniteTopologyFacePoset
public import FiniteTopologyLS
public import FiniteTopologyLSCupSquare
public import FiniteTopologyLSSubdivisionCover
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetTwoMinimumPairs
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ContinuousMap ObstructionStructure

universe u v

/-- An order deformation of the common lower part can unblock a bridge
between two maximal charts. The only required movement of the common
part is a single up-down comparison of order maps. -/
theorem isCategoricalOpen_pair_union_of_common_lower_deformation_bridge
    {C : Type u} [PartialOrder C] [Finite C] {a b i j t : C}
    (g h : {z : C // z ≤ a ∧ z ≤ b} →o C)
    (raise : ∀ z, z.val ≤ h z) (shrink : g ≤ h)
    (hA : ∀ z, h z ≤ a) (hB : ∀ z, h z ≤ b)
    (gI : ∀ z, g z ≤ i) (gJ : ∀ z, g z ≤ j)
    (ia : i ≤ a) (jb : j ≤ b) (it : i ≤ t) (jt : j ≤ t) :
    IsCategoricalOpen {z : WithLowerSet C | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b} := by
  classical
  let U : Set (WithLowerSet C) := {z | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b}
  let D := {z : C // z ≤ a ∧ z ≤ b}
  letI : PartialOrder (WithLowerSet C) := inferInstanceAs (PartialOrder C)
  letI : Finite (WithLowerSet C) := Finite.of_equiv C WithLowerSet.toLowerSet
  let f : U →o C := ⟨fun y => y.val.ofLowerSet, fun _ _ h => h⟩
  let incl : D →o C := ⟨Subtype.val,fun _ _ h => h⟩
  let image (c : D →o C) (r s : C) (z : U) : C :=
    if hz : z.val.ofLowerSet ≤ a ∧ z.val.ofLowerSet ≤ b then c ⟨_,hz⟩
    else if z.val.ofLowerSet ≤ a then r else s
  let mov (c : D →o C) (r s : C) (cr : ∀ z, c z ≤ r) (cs : ∀ z, c z ≤ s) : U →o C :=
    ⟨image c r s, by
      intro y z yz
      have le : y.val.ofLowerSet ≤ z.val.ofLowerSet := yz
      change image c r s y ≤ image c r s z
      by_cases zz : z.val.ofLowerSet ≤ a ∧ z.val.ofLowerSet ≤ b
      · have yy : y.val.ofLowerSet ≤ a ∧ y.val.ofLowerSet ≤ b := ⟨le.trans zz.1,le.trans zz.2⟩
        simpa only [image, dif_pos zz, dif_pos yy] using
          c.monotone (show (⟨y.val.ofLowerSet,yy⟩ : D) ≤ ⟨z.val.ofLowerSet,zz⟩ from le)
      by_cases yy : y.val.ofLowerSet ≤ a ∧ y.val.ofLowerSet ≤ b
      · by_cases za : z.val.ofLowerSet ≤ a
        · simpa only [image, dif_neg zz, dif_pos yy, if_pos za] using cr ⟨y.val.ofLowerSet,yy⟩
        · simpa only [image, dif_neg zz, dif_pos yy, if_neg za] using cs ⟨y.val.ofLowerSet,yy⟩
      have same : y.val.ofLowerSet ≤ a ↔ z.val.ofLowerSet ≤ a := by
        constructor
        · intro ya
          exact z.property.resolve_right (fun zb => yy ⟨ya,le.trans zb⟩)
        · exact le.trans
      simp only [image, dif_neg yy, dif_neg zz, same, le_refl]⟩
  have movement {c e : D →o C} {r s R S : C}
      (cr : ∀ z, c z ≤ r) (cs : ∀ z, c z ≤ s)
      (eR : ∀ z, e z ≤ R) (eS : ∀ z, e z ≤ S)
      (ce : c ≤ e) (rR : r ≤ R) (sS : s ≤ S) : mov c r s cr cs ≤ mov e R S eR eS := by
    intro z
    change image c r s z ≤ image e R S z
    by_cases hz : z.val.ofLowerSet ≤ a ∧ z.val.ofLowerSet ≤ b
    · simpa only [image, dif_pos hz] using ce ⟨_,hz⟩
    by_cases za : z.val.ofLowerSet ≤ a
    · simpa only [image, dif_neg hz, if_pos za] using rR
    · simpa only [image, dif_neg hz, if_neg za] using sS
  have inclA (z : D) : incl z ≤ a := z.property.1
  have inclB (z : D) : incl z ≤ b := z.property.2
  have gA (z : D) : g z ≤ a := (gI z).trans ia
  have gB (z : D) : g z ≤ b := (gJ z).trans jb
  have gt (z : D) : g z ≤ t := (gI z).trans it
  have first : f ≤ mov incl a b inclA inclB := by
    intro z
    change z.val.ofLowerSet ≤ image incl a b z
    by_cases hz : z.val.ofLowerSet ≤ a ∧ z.val.ofLowerSet ≤ b
    · simp only [image,dif_pos hz] 
      exact le_rfl
    by_cases za : z.val.ofLowerSet ≤ a
    · simp only [image,dif_neg hz,if_pos za]
      exact za
    · simp only [image,dif_neg hz,if_neg za]
      exact z.property.resolve_left za
  have second := movement inclA inclB hA hB raise le_rfl le_rfl
  have third := movement gA gB hA hB shrink le_rfl le_rfl
  have fourth := movement gI gJ gA gB le_rfl ia jb
  have fifth := movement gI gJ gt gt le_rfl it jt
  have last : mov g t t gt gt ≤ OrderHom.const U t := by
    intro z
    change image g t t z ≤ t
    by_cases hz : z.val.ofLowerSet ≤ a ∧ z.val.ofLowerSet ≤ b
    · simpa only [image,dif_pos hz] using gt ⟨_,hz⟩
    · simp [image,hz]
  have hom := (lowerSet_homotopic_of_pointwise_le _ _ first).trans
    ((lowerSet_homotopic_of_pointwise_le _ _ second).trans
    ((lowerSet_homotopic_of_pointwise_le _ _ third).symm.trans
    ((lowerSet_homotopic_of_pointwise_le _ _ fourth).symm.trans
    ((lowerSet_homotopic_of_pointwise_le _ _ fifth).trans
      (lowerSet_homotopic_of_pointwise_le _ _ last)))))
  exact ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr (fun _ _ l mem => mem.imp l.trans l.trans),
    WithLowerSet.toLowerSet t, (Homotopic.refl (liftLowerSubspace U)).hcomp hom⟩

/-- A binary cocycle which is zero unless an edge starts at one fixed
minimum can distinguish two upper components of that minimum. -/
theorem WeakDeletionOrderRetract.not_categoricalOpen_minimum_upper_partition
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] (d : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    {p q a b : C} (pq : p ≠ q) (pm : IsMin p)
    (pa : p < a) (pb : p < b) (qa : q ≤ a) (qb : q ≤ b)
    (side : C → Prop) (aSide : side a) (bOther : ¬ side b)
    (keep : ∀ {y z : C}, p < y → y < z → (side y ↔ side z))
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
    by_cases sp : s = p
    · subst s
      have same := keep st' tu'
      simp [w, es, no, (st'.trans tu').ne, same]
    · simp [w,sp,no]
  let c : BinaryOneCocycle C := ⟨w, fun {_ _ _} a b => cross a b⟩
  obtain ⟨ext, agrees⟩ := WeakDeletionOrderRetract.liftOne d weak c
  obtain ⟨pot, exactOn⟩ := ext.exact_on_categoricalOpen categorical
  have lower := IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1
  have hp := lower (d.toSource.monotone pa.le) ha
  have hq := lower (d.toSource.monotone qa) ha
  have ap := exactOn (d.toSource.monotone pa.le) hp ha
  have bp := exactOn (d.toSource.monotone pb.le) hp hb
  have aq := exactOn (d.toSource.monotone qa) hq ha
  have bq := exactOn (d.toSource.monotone qb) hq hb
  simp [agrees, c, w, pa.ne, aSide, bOther, Ne.symm pq] at ap bp aq bq
  have zero (z : ZMod 2) : z + z = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have contradiction : (1 : ZMod 2) = 0 := by
    linear_combination ap + bp + aq + bq + zero (pot (d.toSource p)) +
      zero (pot (d.toSource q)) + zero (pot (d.toSource a)) + zero (pot (d.toSource b))
  exact one_ne_zero contradiction

end FiniteTopology
