module

public import FiniteTopologyTwoZeroRiseOutside

@[expose] public section

namespace FiniteTopology.TwoZeroRise
open Set Topology ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {Q : Type u} [PartialOrder Q] {a b : Q}
variable {i j c : Q}

theorem third_of_omission [Finite Q] (core : NoBeat Q)
    (roof : ∀ z, IsMax z → z = a ∨ z = b ∨ z = c)
    {y : Q} (ym : ¬ IsMax y) (ya : ¬ y ≤ a) : y ≤ c := by
  obtain ⟨u,v,uv,um,vm,yu,yv⟩ := exists_two_maxima_above core ym
  rcases roof u um with e|e|e
  · exact (ya (e ▸ yu.le)).elim
  · rcases roof v vm with f|f|f
    · exact (ya (f ▸ yv.le)).elim
    · exact (uv (e.trans f.symm)).elim
    exact f ▸ yv.le
  exact e ▸ yu.le

theorem PairTest.split_pair [Fintype Q] (h : PairTest a b)
    (core : NoBeat Q) (few : (middle Q).card ≤ 3)
    (roof : ∀ z, IsMax z → z = a ∨ z = b ∨ z = c)
    (left : Side a b i) (right : Side b a j)
    (only : ∀ y, Side a b y → y = i)
    {p q : Meet a b} (split : ¬ (comparabilitySetoid (Meet a b)).r p q) :
    PairedOpen a b := by
  have swap (z : Q) (zm : IsMax z) : z = b ∨ z = a ∨ z = c := by
    rcases roof z zm with e|e|e
    · exact .inr (.inl e)
    · exact .inl e
    exact .inr (.inr e)
  have ic := third_of_omission core swap left.1.2 left.2.2
  have jc := third_of_omission core roof right.1.2 right.2.2
  obtain ⟨r,up,stay,chosen⟩ := h.representatives few left right only split
  by_cases across : ∀ z : Q, z < b → z ≤ c
  · exact h.move_inside left.2.1.le ic across p r up stay chosen
  push Not at across
  obtain ⟨x,xb,xc⟩ := across
  have xa := Classical.byContradiction (fun na =>
    xc (third_of_omission core roof (fun m => m.not_lt xb) na))
  let z : Meet a b := ⟨x,xa,xb.le⟩
  let t := r z
  have tc : ¬ t.val ≤ c := fun e => xc ((show x ≤ t.val from up z).trans e)
  obtain ⟨u,ut,ui⟩ := chosen z
  have tm : IsMiddle t.val := by
    refine h.shared ?_
    intro m
    exact tc ((show t.val ≤ u.val from m ut).trans (ui.le.trans ic))
  have ti : t.val ≠ i := fun e => tc (e ▸ ic)
  have tj : t.val ≠ j := fun e => tc (e ▸ jc)
  exact h.move_outside roof left right ic jc t.property.1 t.property.2 tc
    (fun _ y => one_of_three_middle few tm left.1 right.1 ti tj (left.away right) y) split

/-- A same-colour pair in a beat-free order with three peaks
and at most three middle points is categorical whenever the
common lower set has no fork above a nonminimum. The number
of minima is arbitrary. -/
theorem PairTest.three_peaks [Fintype Q] (h : PairTest a b)
    (core : NoBeat Q) (few : (middle Q).card ≤ 3)
    (roof : ∀ z, IsMax z → z = a ∨ z = b ∨ z = c)
    (path : (comparabilitySetoid Q).r b a) (free : NoFork (Meet a b)) :
    PairedOpen a b := by
  by_cases shared : Nonempty (Meet a b)
  · obtain ⟨q⟩ := shared
    by_cases paths : ∀ p, (comparabilitySetoid (Meet a b)).r p q
    · exact h.connected_pair few free q paths
    push Not at paths
    obtain ⟨p,split⟩ := paths
    let rev : Meet a b → Meet b a := fun x => ⟨x.val,x.property.symm⟩
    let back : Meet b a → Meet a b := fun x => ⟨x.val,x.property.symm⟩
    have rotated : ¬ (comparabilitySetoid (Meet b a)).r (rev p) (rev q) :=
      fun r => split (r.lift back (fun _ _ e => e.imp (fun k => k) (fun k => k)))
    obtain ⟨i,left⟩ := h.side_of_split split
    obtain ⟨j,right⟩ := h.swap.side_of_split rotated
    rcases Side.only_side few left right with first|second
    · exact h.split_pair core few roof left right first split
    have other (z : Q) (zm : IsMax z) : z = b ∨ z = a ∨ z = c := by
      rcases roof z zm with e|e|e
      · exact .inr (.inl e)
      · exact .inl e
      exact .inr (.inr e)
    exact (h.swap.split_pair core few other right left second rotated).symm
  exact isCategoricalOpen_pair_union_of_disjoint_lower path
    (fun z za zb => shared ⟨⟨z,za,zb⟩⟩)

#print axioms third_of_omission
#print axioms PairTest.split_pair
#print axioms PairTest.three_peaks
end FiniteTopology.TwoZeroRise
