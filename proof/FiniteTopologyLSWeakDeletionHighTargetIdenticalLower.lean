module

public import FiniteTopologyFacePoset
public import FiniteTopologyHomotopyFence
public import FiniteTopologyLSWeakDeletionHighTargetThreeMinimaTwoMiddle
public import FiniteTopologySmallLSForestCharts

@[expose] public section

namespace FiniteTopology

open Set Topology

universe u

/-- If the same contractible lower order lies strictly below every tip, and
these are precisely the non-tip points of the open, a contraction of that
lower order extends by fixing all the maximal tips. -/
theorem contractible_union_of_identical_strict_lower
    {P : Type u} [PartialOrder P] [Finite P] {T L : Set P}
    (tips : ∀ t ∈ T, IsMax t) (shape : ∀ t ∈ T, ∀ y, y < t ↔ y ∈ L)
    (contractible : ContractibleSpace (WithLowerSet L)) :
    ContractibleSpace (WithLowerSet {y : P // y ∈ L ∨ y ∈ T}) := by
  classical
  let W := {y : P // y ∈ L ∨ y ∈ T}
  let includeL (y : L) : W := ⟨y.val, Or.inl y.property⟩
  have liftMonotone (g : L →o L) : Monotone
      (fun y : W => if h : y.val ∈ L then includeL (g ⟨y.val, h⟩) else y) := by
    intro x y xy
    change x.val ≤ y.val at xy
    by_cases yl : y.val ∈ L
    · have xl : x.val ∈ L := by
        by_contra outside
        have xt := x.property.resolve_left outside
        have same := le_antisymm xy ((tips _ xt) xy)
        exact outside (same.symm ▸ yl)
      simpa only [dif_pos yl, dif_pos xl] using
        (show (includeL (g ⟨x.val, xl⟩) : W) ≤ includeL (g ⟨y.val, yl⟩) from g.monotone xy)
    · by_cases xl : x.val ∈ L
      · have lt : (g ⟨x.val, xl⟩).val < y.val :=
          (shape _ (y.property.resolve_left yl) _).mpr (g ⟨x.val, xl⟩).property
        simpa only [dif_neg yl, dif_pos xl] using (show includeL (g ⟨x.val, xl⟩) ≤ y from lt.le)
      · simpa only [dif_neg yl, dif_neg xl] using (show x ≤ y from xy)
  let lift (g : L →o L) : W →o W :=
    ⟨fun y => if h : y.val ∈ L then includeL (g ⟨y.val, h⟩) else y, liftMonotone g⟩
  have liftId : lift OrderHom.id = OrderHom.id := by
    ext y
    by_cases hl : y.val ∈ L <;> simp [lift, hl, includeL]
  have liftLe {g h : L →o L} (le : g ≤ h) : lift g ≤ lift h := by
    intro y
    change (if hl : y.val ∈ L then includeL (g ⟨y.val, hl⟩) else y) ≤
      (if hl : y.val ∈ L then includeL (h ⟨y.val, hl⟩) else y)
    by_cases hl : y.val ∈ L
    · simpa only [dif_pos hl] using
        (show includeL (g ⟨y.val, hl⟩) ≤ includeL (h ⟨y.val, hl⟩) from le ⟨y.val, hl⟩)
    · simp [hl]
  obtain ⟨point, contraction⟩ :=
    (contractible_iff_id_nullhomotopic (WithLowerSet L)).mp contractible
  let center : L := point.ofLowerSet
  have steps : Relation.EqvGen (· ≤ ·) OrderHom.id (OrderHom.const L center) :=
    lowerSet_homotopic_iff_eqvGen_le.mp (by simpa only [WithLowerSet.map_id] using! contraction)
  have lifted := map_eqvGen lift (fun _ _ le => liftLe le) steps
  rw [liftId] at lifted
  have bottom (y : W) : includeL center ≤ lift (OrderHom.const L center) y := by
    change includeL center ≤ (if h : y.val ∈ L then includeL ((OrderHom.const L center) ⟨y.val, h⟩) else y)
    by_cases hl : y.val ∈ L
    · rw [dif_pos hl]
      exact le_rfl
    · rw [dif_neg hl]
      exact ((shape _ (y.property.resolve_left hl) _).mpr center.property).le
  have first := lowerSet_homotopic_iff_eqvGen_le.mpr lifted
  have last := lowerSet_homotopic_of_pointwise_le (OrderHom.const W (includeL center))
    (lift (OrderHom.const L center)) bottom
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨WithLowerSet.toLowerSet (includeL center), by
    simpa only [WithLowerSet.map_id] using! first.trans last.symm⟩

end FiniteTopology
