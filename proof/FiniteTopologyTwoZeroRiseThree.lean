module

public import FiniteTopologyTwoZeroRiseTriple

@[expose] public section

namespace FiniteTopology.TwoZeroRise
open Set Topology ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {Q : Type u} [PartialOrder Q] {a b : Q}
variable [Fintype Q]

/-- A partner incomparable with a given middle point precludes
two strict middle successors among at most three middle points. -/
theorem PairTest.no_fork (h : PairTest a b)
    (few : (middle Q).card ≤ 3)
    (partner : ∀ z : Q, IsMiddle z → ∃ y, IsMiddle y ∧ ¬ z ≤ y) :
    NoFork (Meet a b) := by
  intro x u v xm xu xv
  have hm := h.shared xm
  have hu := h.shared (show ¬ IsMin u from fun m => m.not_lt xu)
  have hv := h.shared (show ¬ IsMin v from fun m => m.not_lt xv)
  obtain ⟨y,hy,xy⟩ := partner x.val hm
  have ne₁ : x.val ≠ u.val := fun e => xu.ne (Subtype.ext e)
  have ne₂ : x.val ≠ v.val := fun e => xv.ne (Subtype.ext e)
  by_contra uv
  have ne₃ : u.val ≠ v.val := fun e => uv (Subtype.ext e)
  apply xy
  rcases one_of_three_middle few hm hu hv ne₁ ne₂ ne₃ hy with e|e|e
  · exact e.ge
  · exact (show x.val ≤ u.val from xu.le).trans e.ge
  exact (show x.val ≤ v.val from xv.le).trans e.ge

theorem pair_of_colours (size : 2 < (maxima Q).card)
    (f : Q → Fin 2)
    (good : ∀ i, BinaryOpen {z | ∃ a, IsMax a ∧ f a = i ∧ z ≤ a}) :
    ∃ a b : Q, PairTest a b := by
  let g : ↥(maxima Q) → Fin 2 := fun u => f u.val
  have bad : ¬ Function.Injective g := by
    intro inj
    have small := Fintype.card_le_of_injective g inj
    rw [Fintype.card_coe,Fintype.card_fin] at small
    exact size.not_ge small
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨a,b,eq,ne⟩ := bad
  have am := mem_maxima.mp a.property
  have bm := mem_maxima.mp b.property
  refine ⟨a.val,b.val,am,bm,fun e => ne (Subtype.ext e),?_⟩
  refine (good (f a.val)).shrink (fun _ _ xy e => e.imp xy.trans xy.trans) ?_
  intro z hz
  rcases hz with ha|hb
  · exact ⟨a.val,am,rfl,ha⟩
  exact ⟨b.val,bm,eq.symm,hb⟩

theorem three_roof (size : (maxima Q).card = 3)
    (am : IsMax a) (bm : IsMax b) (ab : a ≠ b) :
    ∃ c : Q, ∀ z, IsMax z → z = a ∨ z = b ∨ z = c := by
  classical
  have pair : ({a,b} : Finset Q).card = 2 := by simp [ab]
  have some : ∃ c ∈ maxima Q, c ≠ a ∧ c ≠ b := by
    by_contra n
    have sub : maxima Q ⊆ ({a,b} : Finset Q) := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton]
      by_cases za : z = a
      · exact .inl za
      exact .inr (Classical.byContradiction (fun zb => n ⟨z,hz,za,zb⟩))
    have le := Finset.card_le_card sub
    omega
  obtain ⟨c,cm,ca,cb⟩ := some
  have sub : ({a,b,c} : Finset Q) ⊆ maxima Q := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact mem_maxima.mpr am
    · exact mem_maxima.mpr bm
    exact cm
  have card : ({a,b,c} : Finset Q).card = 3 := by simp [ab,ca.symm,cb.symm]
  have eq := Finset.eq_of_subset_of_card_le sub (size.trans card.symm).le
  refine ⟨c,?_⟩
  intro z zm
  have mem := mem_maxima.mpr zm
  rw [← eq] at mem
  simpa only [Finset.mem_insert,Finset.mem_singleton] using mem

/-- With three peaks and at most three middle points, paired
middle points suffice to upgrade a homological two-colouring
to an ordinary categorical two-cover. No size bound on the
bottom layer and no weak extension are required. -/
theorem ordinary_of_three_peaks (size : (maxima Q).card = 3)
    (few : (middle Q).card ≤ 3) (core : NoBeat Q)
    (conn : orderComponentCount Q = 1)
    (partner : ∀ z : Q, IsMiddle z → ∃ y, IsMiddle y ∧ ¬ z ≤ y)
    (f : Q → Fin 2)
    (good : ∀ i, BinaryOpen {z | ∃ a, IsMax a ∧ f a = i ∧ z ≤ a}) :
    HasCategoricalOpenCover (WithLowerSet Q) 2 := by
  obtain ⟨a,b,h⟩ := pair_of_colours (show 2 < (maxima Q).card by omega) f good
  obtain ⟨c,roof⟩ := three_roof size h.am h.bm h.ab
  have path := (orderComponentCount_eq_one_iff_connected a).mp conn b
  have cat := h.three_peaks core few roof path (h.no_fork few partner)
  have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_categorical_pair h.am h.bm h.ab cat
  rw [size] at cover
  exact cover

#print axioms PairTest.no_fork
#print axioms pair_of_colours
#print axioms three_roof
#print axioms ordinary_of_three_peaks
end FiniteTopology.TwoZeroRise
