module

public import FiniteTopologyTwoZeroRiseReps

@[expose] public section

namespace FiniteTopology.TwoZeroRise
open Set Topology ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {Q : Type u} [PartialOrder Q] {a b : Q}
variable {i j c t : Q}

/-- A shared middle point t not lying under c forces a common
lower bound of t and the two side points. This argument uses
one explicit binary cocycle and no bound on the minima. -/
theorem PairTest.outside_witness (h : PairTest a b)
    (roof : ∀ z, IsMax z → z = a ∨ z = b ∨ z = c)
    (left : Side a b i) (right : Side b a j) (ic : i ≤ c) (jc : j ≤ c)
    (ta : t ≤ a) (tb : t ≤ b) (tc : ¬ t ≤ c)
    (all : ∀ z, IsMiddle z → z = t ∨ z = i ∨ z = j)
    {r : Q} (ra : r ≤ a) (rb : r ≤ b) (ri : r ≤ i) (rt : ¬ r ≤ t) :
    ∃ p : Q, p ≤ t ∧ p ≤ i ∧ p ≤ j := by
  classical
  by_contra deny
  have ti : ¬ t ≤ i := fun e => tc (e.trans ic)
  have tj : ¬ t ≤ j := fun e => tc (e.trans jc)
  have it : ¬ i ≤ t := fun e => left.2.2 (e.trans tb)
  have jt : ¬ j ≤ t := fun e => right.2.2 (e.trans ta)
  have ji : ¬ j ≤ i := fun e => right.2.2 (e.trans left.2.1.le)
  have above (z : Q) (tz : t < z) : z = a ∨ z = b := by
    by_cases mx : IsMax z
    · exact (roof z mx).imp_right (fun u => u.resolve_right (fun e => tc (e ▸ tz.le)))
    rcases all z ⟨fun m => m.not_lt tz,mx⟩ with e|e|e
    · exact (tz.ne e.symm).elim
    · exact (ti (e ▸ tz.le)).elim
    exact (tj (e ▸ tz.le)).elim
  let v (x y : Q) : ZMod 2 :=
    if y = a then (if x ≤ i then 1 else 0)
    else if (y = b ∨ y = t) ∧ x ≤ t ∧ x ≤ i then 1 else 0
  have ok (x y z : Q) (xy : x < y) (yz : y < z) : v x y + v y z = v x z := by
    have ym : IsMiddle y := ⟨fun m => m.not_lt xy,fun m => m.not_lt yz⟩
    have ya : y ≠ a := fun e => ym.2 (e.symm ▸ h.am)
    have yb : y ≠ b := fun e => ym.2 (e.symm ▸ h.bm)
    rcases all y ym with e|e|e
    · subst y
      rcases above z yz with rfl|rfl
      · simp [v,ya,yb,xy.le,ti]
      simp [v,ya,yb,xy.le,ti,h.ab.symm]
    · subst y
      have zb : z ≠ b := fun e => left.2.2 (e ▸ yz.le)
      have zt : z ≠ t := fun e => it (e ▸ yz.le)
      have ne : i ≠ t := fun e => it e.le
      simp [v,ya,yb,ne,zb,zt,xy.le]
    subst y
    have za : z ≠ a := fun e => right.2.2 (e ▸ yz.le)
    have ne : j ≠ t := fun e => jt e.le
    have nx : ¬ (x ≤ t ∧ x ≤ i) := fun e => deny ⟨x,e.1,e.2,xy.le⟩
    simp [v,ya,yb,ne,za,ji,nx]
  have eq := h.rectangle v ok ta tb ra rb
  simp [v,h.ab.symm,ti,rt,ri] at eq

#print axioms PairTest.outside_witness
end FiniteTopology.TwoZeroRise
