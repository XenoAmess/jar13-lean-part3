module

public import FiniteTopologyFirstSubdivisionRestriction

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C]


variable {P : Type u} [PartialOrder P] [Finite P] {x : P}

/-- The two-middle transfer, in the remaining case that both middle
points are incomparable and have common bounds on both sides. -/
theorem pair_transfer (weak : IsWeakPoint x)
    (base : {z : P // z ≠ x})
    (paths : ∀ y, (comparabilitySetoid {z : P // z ≠ x}).r y base)
    {r s a b : {z : P // z ≠ x}} (mid : Middles r s)
    (rs : ¬ r ≤ s) (sr : ¬ s ≤ r) (ar : a < r) (as' : a < s)
    (rb : r < b) (sb : s < b) {k : Nat}
    (before : HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision P)) k) :
    HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision {z : P // z ≠ x})) k := by
  let Q := {z : P // z ≠ x}
  let diagram : WeakDeletionOrderRetract x Q := ⟨OrderHom.id,OrderHom.id,fun _ => rfl⟩
  let m := diagram.toSource
  obtain ⟨f,ok,fixes⟩ := weak_projection weak mid rs sr ar as' rb sb
  obtain ⟨U,cat,cover⟩ := before
  let A (i : Fin k) : Set (BarycentricSubdivision Q) :=
    {t | IsMax t ∧ WithLowerSet.toLowerSet (barycentricMap m t) ∈ U i}
  have joined : ∀ y z : Q, (comparabilitySetoid Q).r y z :=
    fun y z => (comparabilitySetoid Q).trans (paths y) ((comparabilitySetoid Q).symm (paths z))
  refine ⟨fun i => chart (A i),?_,?_⟩
  · intro i
    have maps : ∀ t ∈ A i, WithLowerSet.toLowerSet (barycentricMap m t) ∈ U i :=
      fun _ h => h.2
    have pot := pull m (WeakDeletionOrderRetract.liftOne diagram weak) (cat i) maps
    exact categorical_pair joined mid m (cat i) (fun _ h => h.1) pot maps f ok fixes
  · intro y
    obtain ⟨t,top⟩ := (Set.toFinite (Ici y.ofLowerSet)).exists_maximal
      ⟨y.ofLowerSet,show y.ofLowerSet ≤ y.ofLowerSet from le_rfl⟩
    have yt : y.ofLowerSet ≤ t := top.prop
    have tm : IsMax t := fun _ tz => top.le_of_ge (yt.trans tz) tz
    obtain ⟨i,hi⟩ := cover (WithLowerSet.toLowerSet (barycentricMap m t))
    exact ⟨i,t,⟨tm,hi⟩,yt⟩

/-- Any failure of transfer at the first subdivision requires a third
middle vertex in addition to the pair in one interval. -/
theorem third_vertex (weak : IsWeakPoint x)
    (base : {z : P // z ≠ x})
    (paths : ∀ y, (comparabilitySetoid {z : P // z ≠ x}).r y base)
    {k : Nat}
    (before : HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision P)) k)
    (lost : ¬ HasCategoricalOpenCover
      (WithLowerSet (BarycentricSubdivision {z : P // z ≠ x})) k) :
    ∃ a b r s l t h : {z : P // z ≠ x},
      a < r ∧ r < b ∧ a < s ∧ s < b ∧ ¬ r ≤ s ∧ ¬ s ≤ r ∧
      l < t ∧ t < h ∧ t ≠ r ∧ t ≠ s := by
  let Q := {z : P // z ≠ x}
  let diagram : WeakDeletionOrderRetract x Q := ⟨OrderHom.id,OrderHom.id,fun _ => rfl⟩
  obtain ⟨a,b,r,s,ar,rb,as',sb,rs,sr⟩ :=
    interval_obstruction diagram weak base paths before lost
  have no : ¬ Middles r s :=
    fun mid => lost (pair_transfer weak base paths mid rs sr ar as' rb sb before)
  unfold Middles at no
  push Not at no
  obtain ⟨l,t,h,lt',th,tr,ts⟩ := no
  exact ⟨a,b,r,s,l,t,h,ar,rb,as',sb,rs,sr,lt',th,tr,ts⟩

section FiniteLayers
variable {X : Type u} [PartialOrder X] [Fintype X] [DecidableEq X] {p : X}

theorem three_middle (weak : IsWeakPoint p)
    (base : {z : X // z ≠ p})
    (paths : ∀ y, (comparabilitySetoid {z : X // z ≠ p}).r y base)
    {k : Nat}
    (before : HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision X)) k)
    (lost : ¬ HasCategoricalOpenCover
      (WithLowerSet (BarycentricSubdivision {z : X // z ≠ p})) k) :
    3 ≤ (middle {z : X // z ≠ p}).card := by
  obtain ⟨a,b,r,s,l,t,h,ar,rb,as',sb,rs,_,lt',th,tr,ts⟩ :=
    third_vertex weak base paths before lost
  let Q := {z : X // z ≠ p}
  have belongs {i j k : Q} (ij : i < j) (jk : j < k) : j ∈ middle Q :=
    mem_middle.mpr ⟨not_isMin_iff.mpr ⟨i,ij⟩,not_isMax_iff.mpr ⟨k,jk⟩⟩
  have incl : ({t,r,s} : Finset Q) ⊆ middle Q := by
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact belongs lt' th
    · exact belongs ar rb
    · exact belongs as' sb
  have ne : r ≠ s := fun e => rs e.le
  have card : ({t,r,s} : Finset Q).card = 3 := by simp [tr,ts,ne]
  exact card ▸ Finset.card_le_card incl

/-- First subdivision covers pass across a weak deletion with at most
two middle points, for every number of charts and every finite source. -/
theorem two_middle_transfer (weak : IsWeakPoint p)
    (base : {z : X // z ≠ p})
    (paths : ∀ y, (comparabilitySetoid {z : X // z ≠ p}).r y base)
    (few : (middle {z : X // z ≠ p}).card ≤ 2)
    {k : Nat}
    (before : HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision X)) k) :
    HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision {z : X // z ≠ p})) k := by
  by_contra lost
  have need := three_middle weak base paths before lost
  omega
end FiniteLayers

#print axioms pair_transfer
#print axioms third_vertex
#print axioms three_middle
#print axioms two_middle_transfer
end FiniteTopology.ChainIntervals.First
