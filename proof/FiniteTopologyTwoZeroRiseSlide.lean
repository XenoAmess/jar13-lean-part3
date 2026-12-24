module

public import FiniteTopologyTwoZeroRiseThree
public import FiniteTopologyStarCoverAssignment

@[expose] public section

namespace FiniteTopology.TwoZeroRise
open Set Topology ObstructionStructure ContinuousMap StarCover
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {Q : Type u} [PartialOrder Q] {a b : Q}
/-- Lift an ambient contraction of any induced suborder.
The restriction to the chain order follows inside_categorical. -/
theorem interior_of_fence [Finite Q] {D : Set Q} (p : Q)
    (fence : Relation.EqvGen (· ≤ ·)
      (⟨Subtype.val,fun _ _ e => e⟩ : D →o Q) (OrderHom.const D p)) :
    IsCategoricalOpen (InteriorFaces D) := by
  classical
  let S := BarycentricSubdivision Q
  let X := WithLowerSet S
  let _ : PartialOrder X := inferInstanceAs (PartialOrder S)
  let U := InteriorFaces D
  refine ⟨Topology.IsLowerSet.isOpen_iff_isLowerSet.mpr ?_,?_⟩
  · intro a b ab hb x hx
    exact hb x (ab hx)
  · let inclusion : D →o Q := ⟨Subtype.val, fun _ _ h => h⟩
    let restrict : U →o BarycentricSubdivision D :=
      ⟨fun s => ⟨((WithLowerSet.ofLowerSet s.val).val).subtype (· ∈ D), by
        obtain ⟨x, hx⟩ := (WithLowerSet.ofLowerSet s.val).property.1
        exact ⟨⟨x, s.property x hx⟩, Finset.mem_subtype.mpr hx⟩,
        fun _ hx _ hy hn => (WithLowerSet.ofLowerSet s.val).property.2
          (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy) (fun h => hn (Subtype.ext h))⟩,
        fun _ _ h => Finset.subtype_mono h⟩
    let f := (WithLowerSet.map restrict).comp (liftLowerSubspace U)
    let j := WithLowerSet.map (barycentricMap inclusion)
    have hj : j.comp f = (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) := by
      ext s : 1
      apply Subtype.ext
      change (barycentricMap inclusion (restrict s)).val = (WithLowerSet.ofLowerSet s.val).val
      rw [barycentricMap_val]
      ext x
      constructor
      · rintro hx
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_subtype.mp hz
      · intro hx
        exact Finset.mem_image.mpr ⟨⟨x, s.property x hx⟩, Finset.mem_subtype.mpr hx, rfl⟩
    have lift := barycentricMap_homotopic (lowerSet_homotopic_iff_eqvGen_le.mpr fence)
    rw [barycentricMap_const] at lift
    have hyp := (Homotopic.refl f).hcomp lift
    change (j.comp f).Homotopic _ at hyp
    rw [hj] at hyp
    exact ⟨_,hyp⟩

def Tent (a b : Q) (S : Set Q) : Set Q := {z | z = a ∨ z = b ∨ z ∈ S}

/-- A peak can move through i to c if the retained common
vertices are beneath i and lie in one component below b and c. -/
theorem tent_slide [Finite Q] {i c : Q} {S : Set Q}
    (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    (ia : i ≤ a) (ic : i ≤ c)
    (low : ∀ z ∈ S, z ≤ i ∧ z ≤ b ∧ IsMin z)
    (p : Meet c b)
    (paths : ∀ z : S, (comparabilitySetoid (Meet c b)).r
      ⟨z.val,((low _ z.property).1.trans ic),(low _ z.property).2.1⟩ p) :
    IsCategoricalOpen (InteriorFaces (Tent a b S)) := by
  classical
  let T := Tent a b S
  have outside (z : T) (no : z.val ∉ S) : z.val = a ∨ z.val = b :=
    Or.imp_right (fun h => h.resolve_right no) z.property
  let send (u : Q) (g : S →o Q) (z : T) :=
    if inside : z.val ∈ S then g ⟨z.val,inside⟩ else if z.val = a then u else b
  let mov (u : Q) (g : S →o Q) (hu : ∀ z, g z ≤ u) (hb : ∀ z, g z ≤ b) : T →o Q :=
    ⟨send u g,by
      intro x y xy
      rcases xy.eq_or_lt with rfl|strict
      · exact le_rfl
      have lt : x.val < y.val := strict
      have hit : x.val ∈ S := by
        by_contra n
        rcases outside x n with e|e
        · exact am.not_lt (e ▸ lt)
        exact bm.not_lt (e ▸ lt)
      have miss : y.val ∉ S := fun e => (low _ e).2.2.not_lt lt
      change send u g x ≤ send u g y
      by_cases ya : y.val = a
      · simpa only [send,dite_eq_left hit,dite_eq_right miss,ite_eq_left ya] using hu ⟨_,hit⟩
      simpa only [send,dite_eq_left hit,dite_eq_right miss,ite_eq_right ya] using hb ⟨_,hit⟩⟩
  let incl : S →o Q := ⟨Subtype.val,fun _ _ e => e⟩
  have bottom (z : S) : incl z ≤ i := (low _ z.property).1
  have right (z : S) : incl z ≤ b := (low _ z.property).2.1
  let k : T →o Q := ⟨Subtype.val,fun _ _ e => e⟩
  let step := mov i incl bottom right
  have down : step ≤ k := by
    intro z
    change send i incl z ≤ z.val
    by_cases h : z.val ∈ S
    · simp only [send,dite_eq_left h];exact le_rfl
    rcases outside z h with e|e
    · simp only [send,dite_eq_right h,ite_eq_left e];exact ia.trans e.ge
    simp only [send,dite_eq_right h,ite_eq_right (e.trans_ne ab.symm)];exact e.ge
  let d : S →o Meet c b := ⟨fun z => ⟨z.val,(bottom z).trans ic,right z⟩,fun _ _ e => e⟩
  let lift (g : S →o Meet c b) :=
    mov c (⟨fun z => (g z).val,fun _ _ e => g.monotone e⟩ : S →o Q)
      (fun z => (g z).property.1) (fun z => (g z).property.2)
  have up : step ≤ lift d := by
    intro z
    change send i incl z ≤ send c incl z
    by_cases h : z.val ∈ S
    · simp [send,h]
    simp only [send,dite_eq_right h]
    by_cases e : z.val = a <;> simp [e,ic]
  have post {u v : S →o Meet c b} (f : Relation.EqvGen (· ≤ ·) u v) :
      Relation.EqvGen (· ≤ ·) (lift u) (lift v) := by
    induction f with
    | rel u v le =>
      refine .rel _ _ ?_
      intro z
      by_cases h : z.val ∈ S
      · exact show (lift u) z ≤ (lift v) z from by
          change send c (⟨fun z => (u z).val,fun _ _ e => u.monotone e⟩ : S →o Q) z ≤
            send c (⟨fun z => (v z).val,fun _ _ e => v.monotone e⟩ : S →o Q) z
          simp only [send,dite_eq_left h]
          exact le ⟨_,h⟩
      change send c (⟨fun z => (u z).val,fun _ _ e => u.monotone e⟩ : S →o Q) z ≤
        send c (⟨fun z => (v z).val,fun _ _ e => v.monotone e⟩ : S →o Q) z
      simp only [send,dite_eq_right h,le_refl]
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ one two => exact .trans _ _ _ one two
  have fixed (x y : S) (xy : x ≤ y) : d x = d y :=
    Subtype.ext (le_antisymm xy ((low _ y.property).2.2 xy))
  have last : OrderHom.const T p.val ≤ lift (OrderHom.const S p) := by
    intro z
    change p.val ≤ send c (OrderHom.const S p.val) z
    by_cases h : z.val ∈ S
    · simp [send,h]
    by_cases e : z.val = a
    · simpa only [send,dite_eq_right h,ite_eq_left e] using p.property.1
    simpa only [send,dite_eq_right h,ite_eq_right e] using p.property.2
  exact interior_of_fence p.val (.trans _ _ _ (.symm _ _ (.rel _ _ down))
    (.trans _ _ _ (.rel _ _ up) (.trans _ _ _ (post (join_constants d fixed p paths))
      (.symm _ _ (.rel _ _ last)))))

#print axioms interior_of_fence
#print axioms tent_slide
end FiniteTopology.TwoZeroRise
