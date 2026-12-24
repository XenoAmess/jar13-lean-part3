module

public import FiniteTopologyTwoZeroRiseSpecial

@[expose] public section

namespace FiniteTopology.TwoZeroRise
open Set Topology ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {Q : Type u} [PartialOrder Q] {a b : Q}
variable {i j c t : Q}

/-- Distinct common points rule out a direct edge to either peak
at a minimum. -/
theorem PairTest.between (h : PairTest a b) {r : Q} (rm : IsMin r)
    (ra : r ≤ a) (rb : r ≤ b) (ta : t ≤ a) (tb : t ≤ b) (rt : r ≠ t) :
    ∃ y, r < y ∧ y < a := by
  by_contra none
  let p : ↥(Iio a) := ⟨r,h.strict ra rb⟩
  let q : ↥(Iio a) := ⟨t,h.strict ta tb⟩
  have hold (z : ↥(Iio a)) (path : (comparabilitySetoid ↥(Iio a)).r p z) :
      r = z.val := by
    induction path with
    | refl => rfl
    | @tail y z _ e ih =>
      rcases e with yz|zy
      · have rz : r ≤ z.val := ih.le.trans yz
        exact rz.eq_or_lt.resolve_right (fun s => none ⟨_,s,z.property⟩)
      exact (rm ((show z.val ≤ y.val from zy).trans ih.ge)).antisymm
        ((show z.val ≤ y.val from zy).trans ih.ge)
  exact rt (hold q (h.join rb tb))

/-- Every vertex apart from the shared middle's ideal must lie
below both private middle points. -/
theorem PairTest.outer (h : PairTest a b)
    (left : Side a b i) (right : Side b a j)
    (ta : t ≤ a) (tb : t ≤ b)
    (all : ∀ z, IsMiddle z → z = t ∨ z = i ∨ z = j)
    {z : Q} (za : z ≤ a) (zb : z ≤ b) (outside : ¬ z ≤ t) :
    IsMin z ∧ z ≤ i ∧ z ≤ j := by
  have zm : IsMin z := by
    by_contra n
    rcases all z ⟨n,fun m => m.not_lt (h.strict za zb)⟩ with e|e|e
    · exact outside e.le
    · exact left.2.2 (e ▸ zb)
    exact right.2.2 (e ▸ za)
  obtain ⟨u,zu,ua⟩ := h.between zm za zb ta tb (fun e => outside e.le)
  obtain ⟨v,zv,vb⟩ := h.swap.between zm zb za tb ta (fun e => outside e.le)
  refine ⟨zm,?_,?_⟩
  · rcases all u ⟨fun m => m.not_lt zu,fun m => m.not_lt ua⟩ with e|e|e
    · exact (outside (zu.le.trans e.le)).elim
    · exact zu.le.trans e.le
    exact (right.2.2 (e ▸ ua.le)).elim
  rcases all v ⟨fun m => m.not_lt zv,fun m => m.not_lt vb⟩ with e|e|e
  · exact (outside (zv.le.trans e.le)).elim
  · exact (left.2.2 (e ▸ vb.le)).elim
  exact zv.le.trans e.le

theorem PairTest.move_outside [Finite Q] (h : PairTest a b)
    (roof : ∀ z, IsMax z → z = a ∨ z = b ∨ z = c)
    (left : Side a b i) (right : Side b a j) (ic : i ≤ c) (jc : j ≤ c)
    (ta : t ≤ a) (tb : t ≤ b) (tc : ¬ t ≤ c)
    (all : ∀ z, IsMiddle z → z = t ∨ z = i ∨ z = j)
    {p q : Meet a b} (split : ¬ (comparabilitySetoid (Meet a b)).r p q) :
    PairedOpen a b := by
  classical
  have some : ∃ r : Meet a b, ¬ r.val ≤ t := by
    by_contra none
    have pt : p.val ≤ t := Classical.byContradiction (fun n => none ⟨p,n⟩)
    have qt : q.val ≤ t := Classical.byContradiction (fun n => none ⟨q,n⟩)
    exact split ((comparabilitySetoid _).trans
      (b := (⟨t,ta,tb⟩ : Meet a b)) (.single (.inl pt)) (.single (.inr qt)))
  obtain ⟨r,rt⟩ := some
  obtain ⟨_,ri,_⟩ := h.outer left right ta tb all r.property.1 r.property.2 rt
  obtain ⟨w,wt,wi,wj⟩ := h.outside_witness roof left right ic jc ta tb tc all
    r.property.1 r.property.2 ri rt
  let f (u : Q) (x : Meet a b) := if x.val ≤ t then u else x.val
  have stay (u : Q) (x y : Meet a b) (xy : x ≤ y) : f u x = f u y := by
    by_cases yt : y.val ≤ t
    · simp [f,yt,(show x.val ≤ y.val from xy).trans yt]
    have ym := (h.outer left right ta tb all y.property.1 y.property.2 yt).1
    have eq : x.val = y.val := le_antisymm xy (ym xy)
    simp [f,eq]
  let hom (u : Q) : Meet a b →o Q := ⟨f u,fun _ _ xy => (stay u _ _ xy).le⟩
  have second (x : Meet a b) : hom w x ≤ i ∧ hom w x ≤ j := by
    change f w x ≤ i ∧ f w x ≤ j
    by_cases xt : x.val ≤ t
    · simpa only [f,ite_eq_left xt] using And.intro wi wj
    simpa only [f,ite_eq_right xt] using
      (h.outer left right ta tb all x.property.1 x.property.2 xt).2
  have first (x : Meet a b) : x.val ≤ hom t x ∧ hom w x ≤ hom t x ∧
      hom t x ≤ a ∧ hom t x ≤ b := by
    change x.val ≤ f t x ∧ f w x ≤ f t x ∧ f t x ≤ a ∧ f t x ≤ b
    by_cases xt : x.val ≤ t
    · simp [f,xt,wt,ta,tb]
    simp [f,xt,x.property]
  exact isCategoricalOpen_pair_union_of_common_lower_deformation_bridge (hom w) (hom t)
    (fun z => (first z).1) (fun z => (first z).2.1)
    (fun z => (first z).2.2.1) (fun z => (first z).2.2.2)
    (fun z => (second z).1) (fun z => (second z).2)
    left.2.1.le right.2.1.le ic jc

#print axioms PairTest.between
#print axioms PairTest.outer
#print axioms PairTest.move_outside
end FiniteTopology.TwoZeroRise
