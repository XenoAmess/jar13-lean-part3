module

public import FiniteTopologyLSWeakDeletionHighTargetAntichainBridges
public import FiniteTopologyLSWeakDeletionHighTargetAntichainOneShared
public import FiniteTopologyLSWeakDeletionHighTargetCutRectangle

@[expose] public section

namespace FiniteTopology.RiseTight
open Set Topology ContinuousMap ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The intermediate image of the overlap can be lowered differently
on the two sides, provided the intermediate image fits under the new tip. -/
theorem split_bridge
    {C : Type u} [PartialOrder C] [Finite C] {a b i j t : C}
    (p h q : {z : C // z ≤ a ∧ z ≤ b} →o C)
    (raise : ∀ z, z.val ≤ h z) (ph : p ≤ h) (qh : q ≤ h)
    (hA : ∀ z, h z ≤ a) (hB : ∀ z, h z ≤ b) (hT : ∀ z, h z ≤ t)
    (pI : ∀ z, p z ≤ i) (qJ : ∀ z, q z ≤ j)
    (ia : i ≤ a) (jb : j ≤ b) (it : i ≤ t) (jt : j ≤ t) :
    IsCategoricalOpen {z : WithLowerSet C | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b} := by
  classical
  let U : Set (WithLowerSet C) := {z | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b}
  let D := {z : C // z ≤ a ∧ z ≤ b}
  let _ : PartialOrder (WithLowerSet C) := inferInstanceAs (PartialOrder C)
  let _ : Finite (WithLowerSet C) := Finite.of_equiv C WithLowerSet.toLowerSet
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
        simpa only [image, dite_eq_left zz, dite_eq_left yy] using
          c.monotone (show (⟨y.val.ofLowerSet,yy⟩ : D) ≤ ⟨z.val.ofLowerSet,zz⟩ from le)
      by_cases yy : y.val.ofLowerSet ≤ a ∧ y.val.ofLowerSet ≤ b
      · by_cases za : z.val.ofLowerSet ≤ a
        · simpa only [image, dite_eq_right zz, dite_eq_left yy, ite_eq_left za] using cr ⟨y.val.ofLowerSet,yy⟩
        · simpa only [image, dite_eq_right zz, dite_eq_left yy, ite_eq_right za] using cs ⟨y.val.ofLowerSet,yy⟩
      have same : y.val.ofLowerSet ≤ a ↔ z.val.ofLowerSet ≤ a := by
        constructor
        · intro ya
          exact z.property.resolve_right (fun zb => yy ⟨ya,le.trans zb⟩)
        · exact le.trans
      simp only [image, dite_eq_right yy, dite_eq_right zz, same, le_refl]⟩
  have movement {c e : D →o C} {r s R S : C}
      (cr : ∀ z, c z ≤ r) (cs : ∀ z, c z ≤ s)
      (eR : ∀ z, e z ≤ R) (eS : ∀ z, e z ≤ S)
      (ce : c ≤ e) (rR : r ≤ R) (sS : s ≤ S) : mov c r s cr cs ≤ mov e R S eR eS := by
    intro z
    change image c r s z ≤ image e R S z
    by_cases hz : z.val.ofLowerSet ≤ a ∧ z.val.ofLowerSet ≤ b
    · simpa only [image, dite_eq_left hz] using ce ⟨_,hz⟩
    by_cases za : z.val.ofLowerSet ≤ a
    · simpa only [image, dite_eq_right hz, ite_eq_left za] using rR
    · simpa only [image, dite_eq_right hz, ite_eq_right za] using sS
  have inclA (z : D) : incl z ≤ a := z.property.1
  have inclB (z : D) : incl z ≤ b := z.property.2
  have pB (z : D) : p z ≤ b := (ph z).trans (hB z)
  have qT (z : D) : q z ≤ t := (qh z).trans (hT z)
  have first : f ≤ mov incl a b inclA inclB := by
    intro z
    change z.val.ofLowerSet ≤ image incl a b z
    by_cases hz : z.val.ofLowerSet ≤ a ∧ z.val.ofLowerSet ≤ b
    · simp only [image,dite_eq_left hz] 
      exact le_rfl
    by_cases za : z.val.ofLowerSet ≤ a
    · simp only [image,dite_eq_right hz,ite_eq_left za]
      exact za
    · simp only [image,dite_eq_right hz,ite_eq_right za]
      exact z.property.resolve_left za
  have second := movement inclA inclB hA hB raise le_rfl le_rfl
  have third := movement pI pB hA hB ph ia le_rfl
  have fourth := movement pI pB hT hB ph it le_rfl
  have fifth := movement qT qJ hT hB qh le_rfl jb
  have last : mov q t j qT qJ ≤ OrderHom.const U t := by
    intro z
    change image q t j z ≤ t
    by_cases hz : z.val.ofLowerSet ≤ a ∧ z.val.ofLowerSet ≤ b
    · simpa only [image,dite_eq_left hz] using qT ⟨_,hz⟩
    · by_cases za : z.val.ofLowerSet ≤ a
      · simp only [image,dite_eq_right hz,ite_eq_left za,le_refl]
      · simpa only [image,dite_eq_right hz,ite_eq_right za] using jt
  have hom := (lowerSet_homotopic_of_pointwise_le _ _ first).trans
    ((lowerSet_homotopic_of_pointwise_le _ _ second).trans
    ((lowerSet_homotopic_of_pointwise_le _ _ third).symm.trans
    ((lowerSet_homotopic_of_pointwise_le _ _ fourth).trans
    ((lowerSet_homotopic_of_pointwise_le _ _ fifth).symm.trans
      (lowerSet_homotopic_of_pointwise_le _ _ last)))))
  exact ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr (fun _ _ l mem => mem.imp l.trans l.trans),
    WithLowerSet.toLowerSet t, (Homotopic.refl (liftLowerSubspace U)).hcomp hom⟩

#print axioms split_bridge
end FiniteTopology.RiseTight
