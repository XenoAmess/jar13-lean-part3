module

public import FiniteTopologyR865DeepSixCommonLowerCornerRetraction
public import FiniteTopologyR865DeepSixRepeatedMiddleSquareObstruction

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology

/-- Fold several incomparable intermediate points, each to its own retained
lower corner. The surviving order is the inherited order. -/
theorem cover_of_folding_middle_antichain {P : Type*} [PartialOrder P]
    (removed : P → Prop) [DecidablePred removed]
    (corner : ∀ q : P, removed q → {p : P // ¬ removed p})
    (comparable : ∀ {p q : P}, removed p → removed q → p ≤ q → p=q)
    (below : ∀ q h, (corner q h).val ≤ q)
    (sole : ∀ p q, ¬ removed p → (h : removed q) → p ≤ q → p ≤ (corner q h).val)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet P) b) :
    HasCategoricalOpenCover (WithLowerSet {p : P // ¬ removed p}) b := by
  let Q := {p : P // ¬ removed p}
  let act (p : P) : Q := if h : removed p then corner p h else ⟨p,h⟩
  let fold : P →o Q := ⟨act,by
    intro p q le
    by_cases removeQ : removed q
    · by_cases removeP : removed p
      · rcases comparable removeP removeQ le with rfl
        exact le_rfl
      · simp only [act,dite_eq_right removeP,dite_eq_left removeQ]
        exact sole p q removeP removeQ le
    · by_cases removeP : removed p
      · simp only [act,dite_eq_left removeP,dite_eq_right removeQ]
        exact (below p removeP).trans le
      · simp only [act,dite_eq_right removeP,dite_eq_right removeQ]
        exact le⟩
  let into : Q →o P := ⟨Subtype.val,fun _ _ h => h⟩
  have fixed (q : Q) : fold (into q) = q := by
    change act q.val = q
    rw [show act q.val = ⟨q.val,q.property⟩ from dite_eq_right q.property]
  exact cover.of_retraction (WithLowerSet.map into) (WithLowerSet.map fold) (by
    ext q
    exact WithLowerSet.ofLowerSet.injective (fixed q.ofLowerSet))

/-- A value conserved across comparable pairs is constant on a contractible
finite-space upper order topology. -/
theorem constant_of_contractible_upper_comparable {P A : Type*} [PartialOrder P]
    (link : ContractibleSpace (WithUpperSet P)) (key : P → A)
    (constantAlong : ∀ {p q}, p≤q → key p=key q) (x y : P) : key y = key x := by
  letI := link
  let set : Set (WithUpperSet P) := {p | key p.ofUpperSet = key x}
  have forward : IsOpen set := IsUpperSet.isOpen_iff_isUpperSet.mpr fun a b ab inA => by
    have equal := constantAlong (show a.ofUpperSet ≤ b.ofUpperSet from ab)
    exact equal.symm.trans inA
  have backward : IsOpen setᶜ := IsUpperSet.isOpen_iff_isUpperSet.mpr fun a b ab notA inB => by
    have equal := constantAlong (show a.ofUpperSet ≤ b.ofUpperSet from ab)
    exact notA (equal.trans inB)
  have full : set = Set.univ := IsClopen.eq_univ
    ⟨isOpen_compl_iff.mp backward,forward⟩ ⟨WithUpperSet.toUpperSet x,rfl⟩
  have member : WithUpperSet.toUpperSet y ∈ set := full.symm ▸ Set.mem_univ (WithUpperSet.toUpperSet y)
  exact member

#print axioms cover_of_folding_middle_antichain
#print axioms constant_of_contractible_upper_comparable

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
