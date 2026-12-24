module

public import FiniteTopologyTwoZeroRiseForest
public import FiniteTopologyTwoZeroRiseMove
public import FiniteTopologyLSWeakDeletionHighTargetCommonContractible
public import FiniteTopologyLSWeakDeletionHighTargetAntichainNoShared

@[expose] public section

namespace FiniteTopology.TwoZeroRise
open Set Topology ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {Q : Type u} [PartialOrder Q] {a b : Q}
variable {i j t : Q}

/-- A proper side of the intersection. -/
def Side (a b i : Q) : Prop := IsMiddle i ∧ i < a ∧ ¬ i ≤ b

theorem Side.away (left : Side a b i) (right : Side b a j) : i ≠ j :=
  fun e => left.2.2 (e.symm ▸ right.2.1.le)

theorem PairedOpen.symm (ok : PairedOpen a b) : PairedOpen b a := by
  unfold PairedOpen at *
  simpa only [or_comm] using ok

theorem PairTest.shared (h : PairTest a b) {z : Meet a b} (zm : ¬ IsMin z) :
    IsMiddle z.val := by
  refine ⟨?_,fun m => m.not_lt (h.strict z.property.1 z.property.2)⟩
  intro m
  exact zm (fun {y} yz => m (b := y.val) yz)

theorem PairTest.side_of_split (h : PairTest a b) {p q : Meet a b}
    (split : ¬ (comparabilitySetoid (Meet a b)).r p q) :
    ∃ i, Side a b i := by
  obtain ⟨r,_,i,ri,ia,ib⟩ := h.hit split
  exact ⟨i,⟨fun m => m.not_lt ri,fun m => m.not_lt ia⟩,ia,ib⟩

theorem PairTest.common_of_two_sides [Fintype Q] (h : PairTest a b)
    (few : (middle Q).card ≤ 3) (left : Side a b i) (right : Side b a j)
    {z : Meet a b} (zm : ¬ IsMin z) (w : Meet a b) (wm : ¬ IsMin w) :
    w = z := by
  have zi : z.val ≠ i := fun e => left.2.2 (e ▸ z.property.2)
  have zj : z.val ≠ j := fun e => right.2.2 (e ▸ z.property.1)
  rcases one_of_three_middle few (h.shared zm) left.1 right.1 zi zj (left.away right)
      (h.shared wm) with e|e|e
  · exact Subtype.ext e
  · exact (left.2.2 (e ▸ w.property.2)).elim
  exact (right.2.2 (e ▸ w.property.1)).elim

theorem PairTest.exact_of_few [Fintype Q] (h : PairTest a b)
    (few : (middle Q).card ≤ 3) : EdgeExact (Meet a b) := by
  by_cases left : ∃ i, Side a b i
  · by_cases right : ∃ j, Side b a j
    · obtain ⟨i,hi⟩ := left
      obtain ⟨j,hj⟩ := right
      by_cases inter : ∃ z : Meet a b, ¬ IsMin z
      · obtain ⟨z,hz⟩ := inter
        exact EdgeExact.single z (h.common_of_two_sides few hi hj hz)
      intro w
      refine ⟨fun _ => 0,?_⟩
      intro x y xy
      have ym : IsMin y := Classical.byContradiction (fun n => inter ⟨y,n⟩)
      rw [le_antisymm xy (ym xy),w.weight_diag,add_zero]
    let r : Meet b a →o Meet a b := ⟨fun z => ⟨z.val,z.property.symm⟩,fun _ _ e => e⟩
    let e : Meet a b →o Meet b a := ⟨fun z => ⟨z.val,z.property.symm⟩,fun _ _ k => k⟩
    have ok := h.swap.suspend (fun y n yb => Classical.byContradiction
      (fun ya => right ⟨y,⟨n,fun m => m.not_lt yb⟩,yb,ya⟩))
    exact ok.retract r e (fun _ => rfl)
  exact h.suspend (fun y n ya => Classical.byContradiction
    (fun yb => left ⟨y,⟨n,fun m => m.not_lt ya⟩,ya,yb⟩))

/-- For a connected overlap this rules out every pair whose
intersection has no fork above a nonminimum. -/
theorem PairTest.connected_pair [Fintype Q] (h : PairTest a b)
    (few : (middle Q).card ≤ 3) (free : NoFork (Meet a b))
    (p : Meet a b) (paths : ∀ x, (comparabilitySetoid (Meet a b)).r x p) :
    PairedOpen a b := by
  have meet := (h.exact_of_few few).contract free p paths
  exact categorical_lower_subtype_of_contractible {z | z ≤ a ∨ z ≤ b}
    (fun _ _ xy e => e.imp xy.trans xy.trans)
    (contractible_pair_union_of_contractible_common_lower meet)

theorem Side.only_side [Fintype Q]
    (few : (middle Q).card ≤ 3) (left : Side a b i) (right : Side b a j) :
    (∀ y, Side a b y → y = i) ∨ (∀ y, Side b a y → y = j) := by
  by_cases two : ∃ y, Side a b y ∧ y ≠ i
  · obtain ⟨y,hy,yi⟩ := two
    right
    intro z hz
    rcases one_of_three_middle few right.1 left.1 hy.1 (right.away left)
        (right.away hy) yi.symm hz.1 with e|e|e
    · exact e
    · exact (hz.away left e).elim
    exact (hz.away hy e).elim
  exact .inl (fun y hy => Classical.byContradiction (fun n => two ⟨y,hy,n⟩))

#print axioms PairTest.side_of_split
#print axioms PairTest.common_of_two_sides
#print axioms PairTest.exact_of_few
#print axioms PairTest.connected_pair
#print axioms Side.only_side
end FiniteTopology.TwoZeroRise
