module

public import FiniteTopologyFirstSubdivisionLink

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C]


def Compares (a b : C) : Prop := a ≤ b ∨ b ≤ a

/-- A vertex meeting the marked part of the complete layered suborder.
We also choose lower and upper representatives comparable to it. -/
theorem centre (r s : C) {a b : C} (ar : a < r) (as' : a < s)
    (rb : r < b) (sb : s < b) (L : C → Prop)
    (forbid : ∀ {i j u v : C}, i ≠ j → u ≠ v →
      i < r → i < s → j < r → j < s → r < u → r < v → s < u → s < v →
      L i → L j → L r → L s → L u → L v → False) :
    ∃ x p q : C, p < r ∧ p < s ∧ r < q ∧ s < q ∧
      Compares x p ∧ Compares x q ∧ ∀ y, Common r s y → L y → Compares x y := by
  by_cases hr : L r
  case neg =>
    refine ⟨s,a,b,ar,as',rb,sb,Or.inr as'.le,Or.inl sb.le,?_⟩
    rintro y (rfl | rfl | ⟨_,h⟩ | ⟨_,h⟩) link
    · exact (hr link).elim
    · exact Or.inl le_rfl
    · exact Or.inr h.le
    · exact Or.inl h.le
  by_cases hs : L s
  case neg =>
    refine ⟨r,a,b,ar,as',rb,sb,Or.inr ar.le,Or.inl rb.le,?_⟩
    rintro y (rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩) link
    · exact Or.inl le_rfl
    · exact (hs link).elim
    · exact Or.inr h.le
    · exact Or.inl h.le
  by_cases lower : ∃ p, p < r ∧ p < s ∧ ∀ y, y < r → y < s → L y → p = y
  · obtain ⟨p,pr,ps,unique⟩ := lower
    refine ⟨p,p,b,pr,ps,rb,sb,Or.inl le_rfl,Or.inl (pr.trans rb).le,?_⟩
    rintro y (rfl | rfl | ⟨yr,ys⟩ | ⟨ry,_⟩) link
    · exact Or.inl pr.le
    · exact Or.inl ps.le
    · exact Or.inl (unique y yr ys link).le
    · exact Or.inl (pr.trans ry).le
  have upper : ∃ q, r < q ∧ s < q ∧ ∀ y, r < y → s < y → L y → q = y := by
    by_contra denied
    push Not at lower denied
    obtain ⟨i,ir,is',hi,_⟩ := lower a ar as'
    obtain ⟨j,jr,js,hj,ij⟩ := lower i ir is'
    obtain ⟨u,ru,su,hu,_⟩ := denied b rb sb
    obtain ⟨v,rv,sv,hv,uv⟩ := denied u ru su
    exact forbid ij uv ir is' jr js ru rv su sv hi hj hr hs hu hv
  obtain ⟨q,rq,sq,unique⟩ := upper
  refine ⟨q,a,q,ar,as',rq,sq,Or.inr (ar.trans rq).le,Or.inl le_rfl,?_⟩
  rintro y (rfl | rfl | ⟨yr,_⟩ | ⟨ry,sy⟩) link
  · exact Or.inr rq.le
  · exact Or.inr sq.le
  · exact Or.inr (yr.trans rq).le
  · exact Or.inl (unique y ry sy link).le

/-- Map exterior vertices to representatives of the corresponding
extremal levels. This is monotone on the deleted order. -/
theorem projection {r s : C} (middle : Middles r s)
    {p q : C} (pr : p < r) (ps : p < s) (rq : r < q) (sq : s < q) :
    ∃ f : C →o C, (∀ y, Common r s y → f y = y) ∧
      ∀ y, ¬ Common r s y → f y = p ∨ f y = q := by
  classical
  let f (y : C) := if Common r s y then y else if IsMin y then p else q
  have mono : Monotone f := by
    intro y z le
    rcases le.eq_or_lt with e | yz
    · exact (congrArg f e).le
    have l : ¬ Common r s y → IsMin y := by
      intro no
      by_contra bad
      obtain ⟨u,uy⟩ := not_isMin_iff.mp bad
      exact no ((middle uy yz).elim Or.inl (fun h => Or.inr (Or.inl h)))
    have h := not_isMin_iff.mpr ⟨y,yz⟩
    unfold f
    by_cases cy : Common r s y
    · rw [ite_eq_left cy]
      by_cases cz : Common r s z
      · rw [ite_eq_left cz]
        exact yz.le
      rw [ite_eq_right cz,ite_eq_right h]
      rcases cy with e | e | low | high
      · exact e.le.trans rq.le
      · exact e.le.trans sq.le
      · exact (low.1.trans rq).le
      · rcases middle high.1 yz with e | e
        · exact (high.1.ne e.symm).elim
        · exact (high.2.ne e.symm).elim
    rw [ite_eq_right cy,ite_eq_left (l cy)]
    by_cases cz : Common r s z
    · rw [ite_eq_left cz]
      rcases cz with e | e | low | high
      · exact pr.le.trans e.ge
      · exact ps.le.trans e.ge
      · rcases middle yz low.1 with e | e
        · exact (low.1.ne e).elim
        · exact (low.2.ne e).elim
      · exact (pr.trans high.1).le
    rw [ite_eq_right cz,ite_eq_right h]
    exact (pr.trans rq).le
  refine ⟨⟨f,mono⟩,?_,?_⟩
  · intro y cy
    change f y = y
    simp [f,cy]
  intro y no
  change f y = p ∨ f y = q
  by_cases hy : IsMin y <;> simp [f,no,hy]

variable {P : Type u} [PartialOrder P] {x : P}

/-- A map on vertices of P preserving comparability and fixing the
central suborder. Its action on faces is monotone, including at x. -/
theorem weak_projection [Finite P] (weak : IsWeakPoint x)
    {r s a b : {z : P // z ≠ x}} (mid : Middles r s)
    (rs : ¬ r ≤ s) (sr : ¬ s ≤ r) (ar : a < r) (as' : a < s)
    (rb : r < b) (sb : s < b) :
    ∃ f : P → {z : P // z ≠ x},
      (∀ i j, i ≤ j → Compares (f i) (f j)) ∧
      (∀ y : {z : P // z ≠ x}, Common r s y → f y.val = y) := by
  classical
  obtain ⟨c,p,q,pr,ps,rq,sq,cp,cq,all⟩ :=
    centre r s ar as' rb sb Linked (fun {_ _ _ _} => no_link_octahedron weak mid rs sr)
  obtain ⟨g,fixed,out⟩ := projection mid pr ps rq sq
  have incident (y : {z : P // z ≠ x}) (h : Linked y) : Compares c (g y) := by
    by_cases e : Common r s y
    · rw [fixed y e]
      exact all y e h
    rcases out y e with l | l
    · rw [l]
      exact cp
    · rw [l]
      exact cq
  let f (i : P) := if hi : i = x then c else g ⟨i,hi⟩
  have self : f x = c := by simp [f]
  have other (i : P) (hi : i ≠ x) : f i = g ⟨i,hi⟩ := by simp [f,hi]
  refine ⟨f,?_,fun y h => (other y.val y.property).trans (fixed y h)⟩
  intro i j ij
  rcases ij.eq_or_lt with e | lt
  · exact Or.inl (congrArg f e).le
  by_cases hi : i = x
  · subst i
    rw [self,other j lt.ne.symm]
    exact incident _ (Or.inr lt)
  by_cases hj : j = x
  · subst j
    rw [self,other i hi]
    exact Or.symm (incident _ (Or.inl lt))
  rw [other i hi,other j hj]
  exact Or.inl (g.monotone lt.le)

#print axioms centre
#print axioms projection
#print axioms weak_projection
end FiniteTopology.ChainIntervals.First
