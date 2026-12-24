module

public import FiniteTopologyChainIntervalTransfer

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C]

/-- A family of saturated chains. We allow unused points. -/
def Saturated (A : Set (BarycentricSubdivision C)) : Prop :=
  ∀ s ∈ A, ∀ ⦃x y z : C⦄, x ∈ s.val → y ∈ s.val → x ≤ z → z ≤ y → z ∈ s.val

def Used (A : Set (BarycentricSubdivision C)) (x y : C) : Prop :=
  ∃ s ∈ A, x ∈ s.val ∧ y ∈ s.val

/-- A cover of a linearly ordered interval cannot jump past a cut point. -/
theorem cut (line : LinearIntervals C) {x y z p q : C}
    (xy : x ≤ y) (yz : y ≤ z) (xp : x ≤ p) (pq : p ⋖ q) (qz : q ≤ z) :
    q ≤ y ∨ y ≤ p := by
  rcases line xy yz xp (pq.lt.le.trans qz) with h | h
  · exact Or.inr h
  by_cases hy : y ≤ p
  · exact Or.inr hy
  rcases line (xp.trans pq.lt.le) qz xy yz with k | k
  · exact Or.inl k
  exact Or.inl (k.eq_of_not_lt fun l => pq.2 (lt_of_le_not_ge h hy) l).ge

/-- The carrier is unchanged. Keep a comparison if the entire saturated
path from its lower end to its upper end is used, possibly by different faces. -/
structure Span (A : Set (BarycentricSubdivision C)) (line : LinearIntervals C) where
  pt : C

variable {A : Set (BarycentricSubdivision C)} {line : LinearIntervals C}

theorem pt_inj : Function.Injective (Span.pt (A := A) (line := line)) := by
  rintro ⟨a⟩ ⟨b⟩ h
  exact congrArg Span.mk h

instance [Finite C] : Finite (Span A line) := Finite.of_injective _ pt_inj

instance : PartialOrder (Span A line) where
  le x y := x.pt ≤ y.pt ∧ ∀ ⦃a b : C⦄, x.pt ≤ a → a ⋖ b → b ≤ y.pt → Used A a b
  le_refl x := ⟨le_rfl, fun _ _ l e r => (e.lt.not_ge (r.trans l)).elim⟩
  le_trans x y z h k := by
    refine ⟨h.1.trans k.1, ?_⟩
    intro a b l e r
    exact (cut line h.1 k.1 l e r).elim (h.2 l e) (fun t => k.2 t e r)
  le_antisymm _ _ h k := pt_inj (le_antisymm h.1 k.1)

def project (A : Set (BarycentricSubdivision C)) (line : LinearIntervals C) :
    Span A line →o C := ⟨Span.pt, fun _ _ h => h.1⟩

theorem along (sat : Saturated A) (line : LinearIntervals C)
    {s : BarycentricSubdivision C} (hs : s ∈ A)
    {x y : C} (hx : x ∈ s.val) (hy : y ∈ s.val) (le : x ≤ y) :
    (⟨x⟩ : Span A line) ≤ ⟨y⟩ := by
  refine ⟨le, ?_⟩
  intro a b l e r
  exact ⟨s, hs, sat s hs hx hy l (e.lt.le.trans r), sat s hs hx hy (l.trans e.lt.le) r⟩

theorem cover {x y : Span A line} (h : x ⋖ y) :
    x.pt ⋖ y.pt ∧ Used A x.pt y.pt := by
  have less : x.pt < y.pt :=
    lt_of_le_of_ne h.lt.le.1 fun e => h.lt.ne (pt_inj e)
  have c : x.pt ⋖ y.pt := by
    refine ⟨less, ?_⟩
    intro z l r
    let w : Span A line := ⟨z⟩
    have first : x ≤ w := ⟨l.le, fun _ _ p e q => h.lt.le.2 p e (q.trans r.le)⟩
    have last : w ≤ y := ⟨r.le, fun _ _ p e q => h.lt.le.2 (l.le.trans p) e q⟩
    exact h.2 (lt_of_le_of_ne first fun e => l.ne (congrArg Span.pt e))
      (lt_of_le_of_ne last fun e => r.ne (congrArg Span.pt e))
  exact ⟨c, h.lt.le.2 le_rfl c le_rfl⟩

#print axioms cut
#print axioms pt_inj
#print axioms along
#print axioms cover
end FiniteTopology.ChainIntervals.First
