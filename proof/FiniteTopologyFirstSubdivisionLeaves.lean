module

public import FiniteTopologyFirstSubdivisionBridge

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C]


variable {A : Set (BarycentricSubdivision C)} {T : Finset C}

def StepEdge (A : Set (BarycentricSubdivision C)) (x y : C) : Prop :=
  Used A x y ∧ (x ⋖ y ∨ y ⋖ x)

theorem reverse_step {x y : C} (h : StepEdge A x y) : StepEdge A y x := by
  obtain ⟨⟨s,hs,hx,hy⟩,step⟩ := h
  exact ⟨⟨s,hs,hy,hx⟩, step.symm⟩

theorem step_ne {x y : C} (h : StepEdge A x y) : x ≠ y :=
  h.2.elim (fun e => e.lt.ne) (fun e => e.lt.ne.symm)

/-- The remaining part of every chosen chain is an interval in that chain. -/
def Unbroken (A : Set (BarycentricSubdivision C)) (T : Finset C) : Prop :=
  ∀ s ∈ A, ∀ ⦃a b c⦄, a ∈ s.val → b ∈ s.val → c ∈ s.val →
    a ∈ T → c ∈ T → a < b → b < c → b ∈ T

theorem consecutive {s : BarycentricSubdivision C} (maximal : IsMax s)
    {a b : C} (ha : a ∈ s.val) (hb : b ∈ s.val) (ab : a < b)
    (gap : ∀ c ∈ s.val, a < c → c < b → False) : a ⋖ b := by
  classical
  refine ⟨ab, ?_⟩
  intro z az zb
  have all (p : C) (hp : p ∈ s.val) : z ≤ p ∨ p ≤ z := by
    rcases barycentric_comparable s hp ha with h | h
    · exact Or.inr (h.trans az.le)
    rcases barycentric_comparable s hb hp with k | k
    · exact Or.inl (zb.le.trans k)
    rcases h.eq_or_lt with e | l
    · exact Or.inr (e ▸ az.le)
    rcases k.eq_or_lt with e | r
    · exact Or.inl (e.symm ▸ zb.le)
    exact (gap p hp l r).elim
  let t : BarycentricSubdivision C :=
    ⟨insert z s.val, ⟨z,Finset.mem_insert_self _ _⟩, by
      intro i hi j hj _
      rcases Finset.mem_insert.mp hi with e | h
      · subst i
        rcases Finset.mem_insert.mp hj with f | k
        · exact Or.inr f.le
        · exact all j k
      · rcases Finset.mem_insert.mp hj with f | k
        · subst j
          exact (all i h).symm
        · exact barycentric_comparable s h k⟩
  have ht : s ≤ t := Finset.subset_insert _ _
  exact gap z (maximal ht (Finset.mem_insert_self z s.val)) az zb

theorem two_ends (maximal : ∀ s ∈ A, IsMax s) (intact : Unbroken A T)
    {s : BarycentricSubdivision C} (hs : s ∈ A)
    {a b : C} (ha : a ∈ s.val) (hb : b ∈ s.val) (ta : a ∈ T) (tb : b ∈ T)
    (ab : a < b) :
    (∃ z ∈ s.val, z ∈ T ∧ a ⋖ z) ∧ (∃ z ∈ s.val, z ∈ T ∧ z ⋖ b) := by
  classical
  constructor
  · let L := s.val.filter (fun z => a < z ∧ z ≤ b)
    obtain ⟨z,hz,low⟩ := L.exists_minimal ⟨b,Finset.mem_filter.mpr ⟨hb,ab,le_rfl⟩⟩
    obtain ⟨hz,az,zb⟩ := Finset.mem_filter.mp hz
    refine ⟨z,hz,?_,consecutive (maximal s hs) ha hz az ?_⟩
    · exact zb.eq_or_lt.elim (fun e => e.symm ▸ tb) (intact s hs ha hz hb ta tb az)
    · intro c hc ac cz
      exact cz.not_ge (low (Finset.mem_filter.mpr ⟨hc,ac,cz.le.trans zb⟩) cz.le)
  · let R := s.val.filter (fun z => a ≤ z ∧ z < b)
    obtain ⟨z,hz,high⟩ := R.exists_maximal ⟨a,Finset.mem_filter.mpr ⟨ha,le_rfl,ab⟩⟩
    obtain ⟨hz,az,zb⟩ := Finset.mem_filter.mp hz
    refine ⟨z,hz,?_,consecutive (maximal s hs) hz hb zb ?_⟩
    · exact az.eq_or_lt.elim (fun e => e ▸ ta) (fun h => intact s hs ha hz hb ta tb h zb)
    · intro c hc zc cb
      exact zc.not_ge (high (Finset.mem_filter.mpr ⟨hc,az.trans zc.le,cb⟩) zc.le)

def AtMostOne (A : Set (BarycentricSubdivision C)) (T : Finset C) (x : C) : Prop :=
  ∀ ⦃y z⦄, y ∈ T → z ∈ T → StepEdge A x y → StepEdge A x z → y = z

theorem erase_leaf [DecidableEq C] (maximal : ∀ s ∈ A, IsMax s)
    (intact : Unbroken A T) {x : C} (hx : x ∈ T) (leaf : AtMostOne A T x) :
    Unbroken A (T.erase x) := by
  intro s hs a b c ha hb hc ta tc ab bc
  have haT := (Finset.mem_erase.mp ta).2
  have hcT := (Finset.mem_erase.mp tc).2
  refine Finset.mem_erase.mpr ⟨?_, intact s hs ha hb hc haT hcT ab bc⟩
  rintro rfl
  obtain ⟨l,hl,tl,lx⟩ := (two_ends maximal intact hs ha hb haT hx ab).2
  obtain ⟨u,hu,tu,xu⟩ := (two_ends maximal intact hs hb hc hx hcT bc).1
  exact (lx.lt.trans xu.lt).ne (leaf tl tu ⟨⟨s,hs,hb,hl⟩,Or.inr lx⟩
    ⟨⟨s,hs,hb,hu⟩,Or.inl xu⟩)

theorem leaf_neighbor (maximal : ∀ s ∈ A, IsMax s)
    (intact : Unbroken A T) {x : C} (hx : x ∈ T)
    {s : BarycentricSubdivision C} (hs : s ∈ A) (sx : x ∈ s.val)
    {v : C} (hv : v ∈ T) (sv : v ∈ s.val) (ne : v ≠ x) :
    ∃ y ∈ s.val, y ∈ T ∧ StepEdge A x y := by
  rcases barycentric_comparable s sx sv with h | h
  · obtain ⟨y,hy,ty,xy⟩ := (two_ends maximal intact hs sx sv hx hv
      (lt_of_le_of_ne h ne.symm)).1
    exact ⟨y,hy,ty,⟨s,hs,sx,hy⟩,Or.inl xy⟩
  · obtain ⟨y,hy,ty,yx⟩ := (two_ends maximal intact hs sv sx hv hx
      (lt_of_le_of_ne h ne)).2
    exact ⟨y,hy,ty,⟨s,hs,sx,hy⟩,Or.inr yx⟩

#print axioms reverse_step
#print axioms step_ne
#print axioms consecutive
#print axioms two_ends
#print axioms erase_leaf
#print axioms leaf_neighbor
end FiniteTopology.ChainIntervals.First
