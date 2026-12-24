module

public import FiniteTopologyFirstSubdivisionTransfer

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v}


/-- A directed description of a single undirected cut edge. -/
def Separates (E : C → C → Prop) (x y : C) : Prop :=
  ∃ D : C → Prop, D x ∧ ¬ D y ∧
    ∀ u v, E u v → D u → ¬ D v → u = x ∧ v = y

def NoLeaf (E : C → C → Prop) (T : Finset C) : Prop :=
  ∀ x ∈ T, ∀ y : C, ∃ z ∈ T, E x z ∧ z ≠ y

/-- Any edge of the induced subgraph leaving B has the same ordered
pair of endpoints. -/
def SingleBoundary (E : C → C → Prop) (T B : Finset C) : Prop :=
  B ⊆ T ∧ ∃ x ∈ B, ∃ y : C, ∀ u ∈ B, ∀ v ∈ T, E u v → v ∉ B → u = x ∧ v = y

theorem separates_symm {E : C → C → Prop} (sym : ∀ {a b}, E a b → E b a)
    {x y : C} (cut : Separates E x y) : Separates E y x := by
  obtain ⟨D,dx,dy,h⟩ := cut
  refine ⟨fun z => ¬ D z, dy, not_not.mpr dx, ?_⟩
  intro a b ab da db
  exact (h b a (sym ab) (not_not.mp db) da).symm

theorem inner_cut {E : C → C → Prop} {T B : Finset C}
    (sub : B ⊆ T) {x y : C}
    (edge : ∀ u ∈ B, ∀ v ∈ T, E u v → v ∉ B → u = x ∧ v = y)
    {p q : C} (hp : p ∈ B) (hq : q ∈ B) {D : C → Prop}
    (dp : D p) (dq : ¬ D q) (dx : ¬ D x)
    (cut : ∀ u v, E u v → D u → ¬ D v → u = p ∧ v = q) :
    ∃ A : Finset C, A ⊆ B ∧ A.card < B.card ∧ SingleBoundary E T A := by
  classical
  let A := B.filter D
  have incl : A ⊆ B := Finset.filter_subset _ _
  have lt : A.card < B.card := Finset.card_lt_card
    ⟨incl, fun h => dq (Finset.mem_filter.mp (h hq)).2⟩
  refine ⟨A,incl,lt,fun _ h => sub (incl h),p,Finset.mem_filter.mpr ⟨hp,dp⟩,q,?_⟩
  intro u hu v hv uv out
  obtain ⟨uh,du⟩ := Finset.mem_filter.mp hu
  by_cases inside : v ∈ B
  · exact cut u v uv du fun dv => out (Finset.mem_filter.mpr ⟨inside,dv⟩)
  · exact (dx ((edge u uh v hv uv inside).1 ▸ du)).elim

/-- In a finite graph of minimum degree two every side of a bridge
has a nonseparating edge outside any prescribed star. -/
theorem side_not_star {E : C → C → Prop} (sym : ∀ {a b}, E a b → E b a)
    (loop : ∀ {a b}, E a b → a ≠ b) {T B : Finset C} (rich : NoLeaf E T)
    (side : SingleBoundary E T B) (r : C)
    (star : ∀ p ∈ B, ∀ q ∈ B, E p q → p ≠ r → q ≠ r → Separates E p q) : False := by
  classical
  suffices H : ∀ n, ∀ A : Finset C, A.card = n → A ⊆ B → SingleBoundary E T A → False from
    H _ B rfl (fun _ h => h) side
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A size incl hs
    obtain ⟨sub,x,hx,y,edge⟩ := hs
    have all {p q : C} (hp : p ∈ A) (hq : q ∈ A) (pq : E p q) : p = r ∨ q = r := by
      by_contra neither
      obtain ⟨pr,qr⟩ := not_or.mp neither
      obtain ⟨D,dp,dq,k⟩ := star p (incl hp) q (incl hq) pq pr qr
      have impossible : (∃ R : Finset C, R ⊆ A ∧ R.card < A.card ∧ SingleBoundary E T R) → False := by
        rintro ⟨R,sm,lt,ok⟩
        exact ih R.card (lt.trans_eq size) R rfl (fun _ h => incl (sm h)) ok
      by_cases dx : D x
      · apply impossible
        refine inner_cut sub edge hq hp (D := fun z => ¬ D z) dq (not_not.mpr dp)
          (not_not.mpr dx) ?_
        intro u v uv du dv
        exact (k v u (sym uv) (not_not.mp dv) du).symm
      · exact impossible (inner_cut sub edge hp hq dp dq dx k)
    have further (a : C) (ha : a ∈ A) (ne : a ≠ x) (b : C) :
        ∃ c ∈ A, E a c ∧ c ≠ b := by
      obtain ⟨c,hc,ac,cb⟩ := rich a (sub ha) b
      exact ⟨c,Classical.byContradiction fun out => ne (edge a ha c hc ac out).1, ac, cb⟩
    obtain ⟨u,hu,xu,uy⟩ := rich x (sub hx) y
    have h : u ∈ A := Classical.byContradiction fun out => uy (edge x hx u hu xu out).2
    obtain ⟨v,hv,uv,vx⟩ := further u h (loop xu).symm x
    have ur : u = r := (all h hv uv).resolve_right (by
      intro vr
      exact vx (vr.trans ((all hx h xu).resolve_right
        (fun eq => loop uv (eq.trans vr.symm))).symm))
    obtain ⟨w,hw,vw,wu⟩ := further v hv vx u
    exact (all hv hw vw).elim (fun e => loop uv (ur.trans e.symm))
      (fun e => wu (e.trans ur.symm))

/-- A two-vertex cover of the potentially cyclic edges suffices.
No edge with a separating potential can survive the removal of leaves. -/
theorem no_cut_two {E : C → C → Prop} (sym : ∀ {a b}, E a b → E b a)
    (loop : ∀ {a b}, E a b → a ≠ b) {T : Finset C} (rich : NoLeaf E T)
    (r s : C)
    (outer : ∀ a b, E a b → a ≠ r → b ≠ r → a ≠ s → b ≠ s → Separates E a b)
    {p q : C} (hp : p ∈ T) (hq : q ∈ T) (cut : Separates E p q) : False := by
  classical
  obtain ⟨D,dp,dq,h⟩ := cut
  have bad {x y : C} (hx : x ∈ T) {F : C → Prop} (fx : F x) (fr : ¬ F r)
      (k : ∀ u v, E u v → F u → ¬ F v → u = x ∧ v = y) : False := by
    let A := T.filter F
    have side : SingleBoundary E T A := by
      refine ⟨Finset.filter_subset _ _,x,Finset.mem_filter.mpr ⟨hx,fx⟩,y,?_⟩
      intro u hu v hv uv out
      exact k u v uv (Finset.mem_filter.mp hu).2 (fun fv => out (Finset.mem_filter.mpr ⟨hv,fv⟩))
    have ne {z : C} (hz : z ∈ A) : z ≠ r :=
      fun e => fr (e ▸ (Finset.mem_filter.mp hz).2)
    exact side_not_star sym loop rich side s
      (fun a ha b hb ab => outer a b ab (ne ha) (ne hb))
  by_cases dr : D r
  · refine bad (y := p) hq (F := fun z => ¬ D z) dq (not_not.mpr dr) ?_
    intro a b ab da db
    exact (h b a (sym ab) (not_not.mp db) da).symm
  · exact bad hp dp dr h

#print axioms separates_symm
#print axioms inner_cut
#print axioms side_not_star
#print axioms no_cut_two
end FiniteTopology.ChainIntervals.First
