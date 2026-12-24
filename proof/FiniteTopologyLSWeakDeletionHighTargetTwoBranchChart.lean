module

public import FiniteTopologyFacePoset
public import FiniteTopologyLS
public import FiniteTopologyLSSubdivisionCover
public import FiniteTopologyLSWeakDeletionHighTargetPairChartMerge

@[expose] public section

namespace FiniteTopology

open Set Topology ContinuousMap

universe u

/-- If the overlap of two principal ideals is below both anchors,
and the anchors have a common upper bound in the ambient order, the
union of the ideals is categorical. -/
theorem isCategoricalOpen_pair_union_of_compatible_anchors
    {C : Type u} [PartialOrder C] [Finite C] {a b i j c : C}
    (ia : i ≤ a) (jb : j ≤ b) (ic : i ≤ c) (jc : j ≤ c)
    (cross : ∀ y : C, y ≤ a → y ≤ b → y ≤ i ∧ y ≤ j) :
    IsCategoricalOpen {z : WithLowerSet C | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b} := by
  classical
  let U : Set (WithLowerSet C) := {z | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b}
  letI : PartialOrder (WithLowerSet C) := inferInstanceAs (PartialOrder C)
  letI : Finite (WithLowerSet C) := Finite.of_equiv C WithLowerSet.toLowerSet
  let val (z : U) : C := z.val.ofLowerSet
  let f : U →o C := ⟨val, fun _ _ h => h⟩
  let retained (z : U) : Prop := val z ≤ i ∨ val z ≤ j
  have belongsA {z : U} (keep : retained z) (za : val z ≤ a) : val z ≤ i :=
    keep.elim id (fun zj => (cross (val z) za (zj.trans jb)).1)
  have belongsB {z : U} (keep : retained z) (zb : val z ≤ b) : val z ≤ j :=
    keep.elim (fun zi => (cross (val z) (zi.trans ia) zb).2) id
  have same {x y : U} (xy : x ≤ y) (outside : ¬ retained x) : val x ≤ a ↔ val y ≤ a := by
    have le : val x ≤ val y := xy
    constructor
    · intro xa
      exact y.property.resolve_right (fun yb => outside (Or.inl (cross (val x) xa (le.trans yb)).1))
    · exact le.trans
  let move (l r : C) (il : i ≤ l) (jr : j ≤ r) : U →o C :=
    ⟨fun y => if retained y then val y else if val y ≤ a then l else r, by
      intro x y xy
      have le : val x ≤ val y := xy
      by_cases insideY : retained y
      · have insideX : retained x := insideY.imp le.trans le.trans
        simpa only [if_pos insideX, if_pos insideY] using le
      by_cases insideX : retained x
      · by_cases ya : val y ≤ a
        · simpa only [if_pos insideX, if_neg insideY, if_pos ya] using
            (belongsA insideX (le.trans ya)).trans il
        · have yb := y.property.resolve_left ya
          simpa only [if_pos insideX, if_neg insideY, if_neg ya] using
            (belongsB insideX (le.trans yb)).trans jr
      · simp only [if_neg insideX, if_neg insideY, same xy insideX, le_refl]⟩
  have up : f ≤ move a b ia jb := fun z => by
    change val z ≤ if retained z then val z else if val z ≤ a then a else b
    by_cases inside : retained z
    · simp [inside]
    · by_cases za : val z ≤ a
      · simp [inside, za]
      · simpa only [if_neg inside, if_neg za] using z.property.resolve_left za
  have down : move i j le_rfl le_rfl ≤ move a b ia jb := fun z => by
    change (if retained z then val z else if val z ≤ a then i else j) ≤
      (if retained z then val z else if val z ≤ a then a else b)
    by_cases inside : retained z
    · simp [inside]
    · by_cases za : val z ≤ a <;> simp [inside, za, ia, jb]
  have finish : move i j le_rfl le_rfl ≤ OrderHom.const U c := fun z => by
    change (if retained z then val z else if val z ≤ a then i else j) ≤ c
    by_cases inside : retained z
    · simpa only [if_pos inside] using inside.elim (fun zi => zi.trans ic) (fun zj => zj.trans jc)
    · by_cases za : val z ≤ a <;> simp [inside, za, ic, jc]
  have hom := (lowerSet_homotopic_of_pointwise_le f (move a b ia jb) up).trans
    ((lowerSet_homotopic_of_pointwise_le _ _ down).symm.trans
      (lowerSet_homotopic_of_pointwise_le _ _ finish))
  refine ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr (fun _ _ h hz => hz.imp h.trans h.trans),
    WithLowerSet.toLowerSet c, ?_⟩
  exact (Homotopic.refl (liftLowerSubspace U)).hcomp hom

end FiniteTopology
