module

public import FiniteTopologyTwoZeroRisePiece

@[expose] public section

namespace FiniteTopology.TwoZeroRise
open Set Topology ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {Q : Type u} [PartialOrder Q] {a b : Q}
variable {i j c : Q}

/-- Components of an order with at most one nonminimal point
have greatest elements. The map to them is constant on paths. -/
theorem component_tops [Finite Q]
    (one : ∀ x y : Q, ¬ IsMin x → ¬ IsMin y → y = x) :
    ∃ r : Q → Q, (∀ x, x ≤ r x) ∧ ∀ x y, (comparabilitySetoid Q).r x y → r x = r y := by
  classical
  have chooseMax (x : Q) : ∃ z : Q, x ≤ z ∧ IsMax z := by
    obtain ⟨u,hu⟩ := (Set.toFinite (Ici x)).exists_maximal ⟨x,le_rfl⟩
    have xu : x ≤ u := hu.prop
    exact ⟨u,xu,fun _ e => hu.le_of_ge (xu.trans e) e⟩
  choose r up high using chooseMax
  have mono (x y : Q) (xy : x ≤ y) : r x = r y := by
    rcases xy.eq_or_lt with rfl|lt
    · rfl
    have strict : x < r x := lt_of_le_of_ne (up x)
      (fun e => (high x).not_lt (e ▸ lt))
    exact one _ _ (fun m => m.not_lt (lt.trans_le (up y))) (fun m => m.not_lt strict)
  refine ⟨r,up,?_⟩
  intro x y p
  induction p with
  | refl => rfl
  | @tail y z _ e ih =>
    exact ih.trans (e.elim (mono y z) (fun g => (mono z y g).symm))

theorem PairTest.representatives [Fintype Q] (h : PairTest a b)
    (few : (middle Q).card ≤ 3) (left : Side a b i) (right : Side b a j)
    (only : ∀ y, Side a b y → y = i)
    {p q : Meet a b} (split : ¬ (comparabilitySetoid (Meet a b)).r p q) :
    ∃ r : Meet a b → Meet a b, (∀ x, x ≤ r x) ∧
      (∀ x y, x ≤ y → r x = r y) ∧
      ∀ x, ∃ z : Meet a b, z ≤ r x ∧ z.val < i := by
  let T := comparabilitySetoid (Meet a b)
  obtain ⟨r,up,stay⟩ := component_tops (Q := Meet a b)
    (fun _ _ hx hy => h.common_of_two_sides few left right hx _ hy)
  refine ⟨r,up,fun x y xy => stay x y (.single (.inl xy)),?_⟩
  intro x
  have apart : ∃ y, ¬ T.r x y := by
    by_cases xp : T.r x p
    · exact ⟨q,fun xq => split (T.trans (T.symm xp) xq)⟩
    exact ⟨p,xp⟩
  obtain ⟨y,xy⟩ := apart
  obtain ⟨z,path,u,zu,ua,ub⟩ := h.hit xy
  have eq := only u ⟨⟨fun m => m.not_lt zu,fun m => m.not_lt ua⟩,ua,ub⟩
  exact ⟨z,(up z).trans (stay x z path).ge,eq ▸ zu⟩

/-- If every strict predecessor of b lies under c, a componentwise
move of the common part into the overlap of a and c suffices. -/
theorem PairTest.move_inside [Finite Q] (h : PairTest a b)
    (ia : i ≤ a) (ic : i ≤ c) (across : ∀ z : Q, z < b → z ≤ c)
    (p : Meet a b) (r : Meet a b → Meet a b)
    (up : ∀ x, x ≤ r x) (stay : ∀ x y, x ≤ y → r x = r y)
    (chosen : ∀ x, ∃ z : Meet a b, z ≤ r x ∧ z.val < i) :
    PairedOpen a b := by
  classical
  choose s sub below using chosen
  let f : Meet a b →o Q := ⟨fun x => (r x).val,fun _ _ e => (stay _ _ e).le⟩
  let g : Meet a b →o Q := ⟨fun x => (s (r x)).val,fun _ _ e => (congrArg s (stay _ _ e)).le⟩
  let d : ↥(Iio b) → Meet c b := fun z => ⟨z.val,across _ z.property,(show z.val < b from z.property).le⟩
  have ps := h.swap.strict p.property.2 p.property.1
  have shrink (x : Meet a b) : g x ≤ f x := by
    exact (show s (r x) ≤ r x from (sub _).trans (stay x (r x) (up x)).ge)
  refine moving_peak g f (fun x => up x) shrink (fun x => (r x).property.1)
    (fun x => (r x).property.2) (fun x => (below _).le) ia ic ?_ (d ⟨p.val,ps⟩) ?_
  · intro x y xy
    change (s (r x)).val = (s (r y)).val
    rw [stay _ _ xy]
  intro x
  let z := s (r x)
  let u : ↥(Iio b) := ⟨z.val,h.swap.strict z.property.2 z.property.1⟩
  let v : ↥(Iio b) := ⟨p.val,ps⟩
  have path := h.swap.join (p := u) (q := v) z.property.1 p.property.1
  exact path.lift d (fun _ _ e => e.imp (fun a => a) (fun a => a))

#print axioms component_tops
#print axioms PairTest.representatives
#print axioms PairTest.move_inside
end FiniteTopology.TwoZeroRise
