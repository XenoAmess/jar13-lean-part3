module

public import FiniteTopologyTwoZeroRisePair
public import FiniteTopologyLSWeakDeletionHighTargetPairChartMerge

@[expose] public section

namespace FiniteTopology.TwoZeroRise
open Set Topology ContinuousMap
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {Q : Type u} [PartialOrder Q] {a b : Q}
/-- Maps which are constant on comparabilities can be moved
component by component along paths to a single value. -/
theorem join_constants [Finite Q] {R : Type v} [PartialOrder R]
    (g : Q →o R) (fixed : ∀ x y : Q, x ≤ y → g x = g y)
    (t : R) (paths : ∀ x : Q, (comparabilitySetoid R).r (g x) t) :
    Relation.EqvGen (· ≤ ·) g (OrderHom.const Q t) := by
  classical
  let _ := Fintype.ofFinite Q
  suffices step : ∀ s : Finset Q, ∀ c : Q →o R, (∀ x y, x ≤ y → c x = c y) →
      (∀ x, (comparabilitySetoid R).r (c x) t) → (∀ x ∉ s, c x = t) →
      Relation.EqvGen (· ≤ ·) c (OrderHom.const Q t) by
    exact step Finset.univ g fixed paths (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c _ _ done
    have eq : c = OrderHom.const Q t := DFunLike.ext _ _ fun x => done x (by simp)
    exact eq ▸ Relation.EqvGen.refl _
  | @insert i s _ ih =>
    intro c keep path done
    let change (u : R) : Q →o R :=
      ⟨fun z => if c z = c i then u else c z,by
        intro x y xy
        simp [keep x y xy]⟩
    have change_eq (u : R) (z : Q) : change u z = (if c z = c i then u else c z) := rfl
    have mono (u v : R) (uv : u ≤ v) : change u ≤ change v := by
      intro z
      by_cases eq : c z = c i <;> simp [change_eq,eq,uv]
    have move {u : R} (steps : (comparabilitySetoid R).r (c i) u) :
        Relation.EqvGen (· ≤ ·) c (change u) := by
      induction steps with
      | refl =>
        have eq : change (c i) = c := DFunLike.ext _ _ fun z => by simp [change_eq];exact Eq.symm
        rw [eq]
        exact .refl _
      | @tail u v _ edge h =>
        exact .trans _ _ _ h (edge.elim (fun e => .rel _ _ (mono u v e))
          (fun e => .symm _ _ (.rel _ _ (mono v u e))))
    refine .trans _ _ _ (move (path i)) (ih (change t) ?_ ?_ ?_)
    · intro x y xy
      simp [change_eq,keep x y xy]
    · intro x
      by_cases eq : c x = c i
      · simpa only [change_eq,eq,ite_true,eq_self] using (comparabilitySetoid R).refl t
      simpa only [change_eq,ite_eq_right eq] using path x
    intro z hz
    by_cases eq : z = i
    · simp [change_eq,eq]
    simp [change_eq,done z (by simp [eq,hz])]

/-- Move a through i to t, then contract the common lower
images below b and t. The first part follows the existing
common-lower deformation bridge. -/
theorem moving_peak [Finite Q] {i t : Q} (g h : Meet a b →o Q)
    (raise : ∀ z, z.val ≤ h z) (shrink : g ≤ h)
    (hA : ∀ z, h z ≤ a) (hB : ∀ z, h z ≤ b)
    (gI : ∀ z, g z ≤ i) (ia : i ≤ a) (it : i ≤ t)
    (fixed : ∀ x y, x ≤ y → g x = g y)
    (base : Meet t b)
    (paths : ∀ z, (comparabilitySetoid (Meet t b)).r
      ⟨g z,(gI z).trans it,(shrink z).trans (hB z)⟩ base) :
    PairedOpen a b := by
  classical
  let U : Set (WithLowerSet Q) := {z | z.ofLowerSet ≤ a ∨ z.ofLowerSet ≤ b}
  let D := {z : Q // z ≤ a ∧ z ≤ b}
  let _ : PartialOrder (WithLowerSet Q) := inferInstanceAs (PartialOrder Q)
  let _ : Finite (WithLowerSet Q) := Finite.of_equiv Q WithLowerSet.toLowerSet
  let f : U →o Q := ⟨fun y => y.val.ofLowerSet, fun _ _ h => h⟩
  let incl : D →o Q := ⟨Subtype.val,fun _ _ h => h⟩
  let image (c : D →o Q) (r s : Q) (z : U) : Q :=
    if hz : z.val.ofLowerSet ≤ a ∧ z.val.ofLowerSet ≤ b then c ⟨_,hz⟩
    else if z.val.ofLowerSet ≤ a then r else s
  let mov (c : D →o Q) (r s : Q) (cr : ∀ z, c z ≤ r) (cs : ∀ z, c z ≤ s) : U →o Q :=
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
  have movement {c e : D →o Q} {r s R S : Q}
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
  have gA (z : D) : g z ≤ a := (gI z).trans ia
  have gB (z : D) : g z ≤ b := (shrink z).trans (hB z)
  have gt (z : D) : g z ≤ t := (gI z).trans it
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
  have third := movement gA gB hA hB shrink le_rfl le_rfl
  have fourth := movement gI gB gA gB le_rfl ia le_rfl
  have fifth := movement gI gB gt gB le_rfl it le_rfl
  let d : D →o Meet t b :=
    ⟨fun z => ⟨g z,gt z,gB z⟩,fun _ _ e => g.monotone e⟩
  let lift (u : D →o Meet t b) := mov (⟨fun z => (u z).val,fun _ _ e => u.monotone e⟩ : D →o Q)
    t b (fun z => (u z).property.1) (fun z => (u z).property.2)
  have fence {u v : D →o Meet t b} (p : Relation.EqvGen (· ≤ ·) u v) :
      Relation.EqvGen (· ≤ ·) (lift u) (lift v) := by
    induction p with
    | rel u v le => exact .rel _ _ (movement (fun z => (u z).property.1)
        (fun z => (u z).property.2) (fun z => (v z).property.1) (fun z => (v z).property.2) (fun z => le z) le_rfl le_rfl)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ x y => exact .trans _ _ _ x y
  have stage : (WithLowerSet.map (mov g t b gt gB)).Homotopic
      (WithLowerSet.map (lift (OrderHom.const D base))) :=
    lowerSet_homotopic_iff_eqvGen_le.mpr
      (fence (join_constants d (fun x y xy => Subtype.ext (fixed x y xy)) base paths))
  have last : OrderHom.const U base.val ≤ lift (OrderHom.const D base) := by
    intro z
    change base.val ≤ image (OrderHom.const D base.val) t b z
    by_cases hz : z.val.ofLowerSet ≤ a ∧ z.val.ofLowerSet ≤ b
    · simp [image,hz]
    by_cases za : z.val.ofLowerSet ≤ a
    · simpa only [image,dite_eq_right hz,ite_eq_left za] using base.property.1
    simpa only [image,dite_eq_right hz,ite_eq_right za] using base.property.2
  have hom := (lowerSet_homotopic_of_pointwise_le _ _ first).trans
    ((lowerSet_homotopic_of_pointwise_le _ _ second).trans
    ((lowerSet_homotopic_of_pointwise_le _ _ third).symm.trans
    ((lowerSet_homotopic_of_pointwise_le _ _ fourth).symm.trans
    ((lowerSet_homotopic_of_pointwise_le _ _ fifth).trans
      (stage.trans (lowerSet_homotopic_of_pointwise_le _ _ last).symm)))))
  exact ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr (fun _ _ l mem => mem.imp l.trans l.trans),
    WithLowerSet.toLowerSet base.val, (Homotopic.refl (liftLowerSubspace U)).hcomp hom⟩

#print axioms join_constants
#print axioms moving_peak
end FiniteTopology.TwoZeroRise
