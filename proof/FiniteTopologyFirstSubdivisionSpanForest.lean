module

public import FiniteTopologyFirstSubdivisionSpan
import all FiniteTopologyLSWeakDeletionHighTargetOneMiddleForest

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C]


/-- A single potential works throughout one family of faces, even where
the faces have several disconnected components. -/
def Potentials (A : Set (BarycentricSubdivision C)) : Prop :=
  ∀ c : BinaryOneCocycle C, ∃ f : C → ZMod 2,
    ∀ ⦃x y : C⦄, x ≤ y → Used A x y → c.weight x y = f x + f y

theorem forest {A : Set (BarycentricSubdivision C)}
    (line : LinearIntervals C) (potentials : Potentials A) :
    (hasse (Span A line)).IsAcyclic := by
  classical
  have bridge {p a : Span A line} (pa : p ⋖ a) :
      (hasse (Span A line)).IsBridge s(p, a) := by
    obtain ⟨c, formula⟩ := edge_detector line (cover pa).1
    obtain ⟨g, exactOn⟩ := potentials c
    let f (x : Span A line) := g x.pt
    have weights {q r : Span A line} (qr : q ⋖ r) :
        freeEdgeWeight p.pt a.pt q.pt r.pt = f q + f r :=
      (formula (cover qr).1).symm.trans (exactOn qr.lt.le.1 (cover qr).2)
    have selfZero (z : ZMod 2) : z + z = 0 := by
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    have distinct : f p ≠ f a := by
      intro eq
      have one := weights pa
      rw [eq, selfZero] at one
      simp [freeEdgeWeight] at one
    refine isBridge_of_potential (G := hasse (Span A line)) (Or.inl pa) f distinct ?_
    have same {q r : Span A line} (qr : q ⋖ r) (avoid : s(p, a) ≠ s(q, r)) : f q = f r := by
      have no : ¬ (q.pt = p.pt ∧ r.pt = a.pt) := by
        rintro ⟨qp, ra⟩
        exact avoid (by rw [show q = p from pt_inj qp, show r = a from pt_inj ra])
      have eq := weights qr
      simp only [freeEdgeWeight, ite_eq_right no] at eq
      have h := congrArg (fun z : ZMod 2 => z + f r) eq
      simpa only [zero_add, add_assoc, selfZero, add_zero] using h.symm
    intro q r adj avoid
    rcases adj with qr | rq
    · exact same qr avoid
    · exact (same rq (by simpa only [Sym2.eq_swap] using avoid)).symm
  intro y path cyc
  obtain ⟨p, q, edge, _, _⟩ := cycle_has_edge_away_from cyc id Function.injective_id y
  rcases path.adj_of_mem_edges edge with pq | qp
  · have mem : s(p, q) ∈ (hasse (Span A line)).edgeSet := Or.inl pq
    exact (isBridge_iff_forall_cycle_notMem mem).mp (bridge pq) path cyc edge
  · have mem : s(q, p) ∈ (hasse (Span A line)).edgeSet := Or.inl qp
    have bad := (isBridge_iff_forall_cycle_notMem mem).mp (bridge qp) path cyc
    exact bad (by simpa only [Sym2.eq_swap] using edge)


#print axioms forest
end FiniteTopology.ChainIntervals.First
