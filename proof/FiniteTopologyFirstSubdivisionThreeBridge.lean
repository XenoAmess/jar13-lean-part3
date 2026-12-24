module

public import FiniteTopologyFirstSubdivisionBridge

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
universe v
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {C : Type v} {E : C → C → Prop} {T : Finset C}

/-- Each side of a single boundary must contain two vertices of
any set meeting every edge that has no separating potential. -/
theorem side_two_hits (sym : ∀ {a b}, E a b → E b a)
    (loop : ∀ {a b}, E a b → a ≠ b) (rich : NoLeaf E T)
    (W : Finset C) (outer : ∀ a b, E a b → a ∉ W → b ∉ W → Separates E a b)
    {x y : C} (hx : x ∈ T) {F : C → Prop} (fx : F x)
    (k : ∀ u v, E u v → F u → ¬ F v → u = x ∧ v = y) :
    ∃ p ∈ W, ∃ q ∈ W, F p ∧ F q ∧ p ≠ q := by
  classical
  let A := T.filter F
  have side : SingleBoundary E T A := by
    refine ⟨Finset.filter_subset _ _,x,Finset.mem_filter.mpr ⟨hx,fx⟩,y,?_⟩
    intro u hu v hv uv out
    exact k u v uv (Finset.mem_filter.mp hu).2
      (fun fv => out (Finset.mem_filter.mpr ⟨hv,fv⟩))
  by_contra bad
  obtain ⟨r,centre⟩ : ∃ r : C, ∀ a ∈ A, a ∈ W → a = r := by
    by_cases found : ∃ r ∈ W, F r
    · obtain ⟨r,hr,fr⟩ := found
      refine ⟨r,?_⟩
      intro a ha wa
      exact Classical.byContradiction fun ne =>
        bad ⟨a,wa,r,hr,(Finset.mem_filter.mp ha).2,fr,ne⟩
    · exact ⟨x,fun a ha wa => (found ⟨a,wa,(Finset.mem_filter.mp ha).2⟩).elim⟩
  exact side_not_star sym loop rich side r (fun a ha b hb ab ar br =>
    outer a b ab (fun wa => ar (centre a ha wa)) (fun wb => br (centre b hb wb)))

/-- Four distinct hits would be needed to keep a bridge after removing
leaves. The controlling set may therefore have any size up to three. -/
theorem no_cut_three (sym : ∀ {a b}, E a b → E b a)
    (loop : ∀ {a b}, E a b → a ≠ b) (rich : NoLeaf E T)
    (W : Finset C) (size : W.card ≤ 3)
    (outer : ∀ a b, E a b → a ∉ W → b ∉ W → Separates E a b)
    {p q : C} (hp : p ∈ T) (hq : q ∈ T) (cut : Separates E p q) : False := by
  classical
  obtain ⟨D,dp,dq,h⟩ := cut
  obtain ⟨a,wa,b,wb,da,db,ab⟩ := side_two_hits sym loop rich W outer hp dp h
  have rev : ∀ u v, E u v → ¬ D u → ¬ ¬ D v → u = q ∧ v = p := by
    intro u v uv du dv
    exact (h v u (sym uv) (not_not.mp dv) du).symm
  obtain ⟨c,wc,d,wd,nc,nd,cd⟩ :=
    side_two_hits sym loop rich W outer hq (F := fun z => ¬ D z) dq rev
  have ac : a ≠ c := fun eq => nc (eq ▸ da)
  have ad : a ≠ d := fun eq => nd (eq ▸ da)
  have bc : b ≠ c := fun eq => nc (eq ▸ db)
  have bd : b ≠ d := fun eq => nd (eq ▸ db)
  have sub : ({a,b,c,d} : Finset C) ⊆ W := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have wrong := (Finset.card_le_card sub).trans size
  simp [ab,ac,ad,bc,bd,cd] at wrong

#print axioms side_two_hits
#print axioms no_cut_three
end FiniteTopology.ChainIntervals.First
