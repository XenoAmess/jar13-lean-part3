module

public import FiniteTopologyStarCoverCriterion

@[expose] public section

namespace FiniteTopology.StarCover
open Set Topology
universe u
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {P : Type u} [PartialOrder P]

/-- A third centre may be inserted even if it already lies in the core. -/
theorem two_with_centre {a b z : P} (za : Near z a) (zb : Near z b)
    (shared : ∀ p, Near a p → Near b p → Near z p) :
    Reduction (insert a (insert b {z} : Set P)) := by
  have tail : Reduction (insert b ({z} : Set P)) := by
    apply Reduction.add (.one z) (y := z) (Set.mem_singleton z)
    refine Or.inl ⟨zb,?_⟩
    rintro p _ ⟨w,hw,wp⟩
    exact Set.mem_singleton_iff.mp hw ▸ wp
  refine Reduction.add tail (y := z) (Set.mem_insert_of_mem _ (Set.mem_singleton z))
    (Or.inl ⟨za,?_⟩)
  rintro p ap ⟨w,hw,wp⟩
  rcases Set.mem_insert_iff.mp hw with rfl | wz
  · exact shared p ap wp
  · exact Set.mem_singleton_iff.mp wz ▸ wp

theorem min_max_pair {a b : P} (ha : IsMin a) (hb : IsMax b)
    (path : (comparabilitySetoid P).r a b) : Reduction ({a,b} : Set P) := by
  apply Reduction.add (.one b) (y := b) (Set.mem_singleton b)
  by_cases ab : a ≤ b
  · refine Or.inl ⟨Or.inr ab,?_⟩
    rintro p _ ⟨w,hw,wp⟩
    exact Set.mem_singleton_iff.mp hw ▸ wp
  · refine Or.inr ⟨path,?_⟩
    rintro p ap ⟨w,hw,wp⟩
    have bp : Near b p := Set.mem_singleton_iff.mp hw ▸ wp
    exact ab ((Or.elim ap id (fun le => ha le)).trans (Or.elim bp (fun le => hb le) id))

variable [Finite P] {x : P}

def Outside (x : P) (p : {z : P // z ≠ x}) : Prop :=
  ¬ p.val ≤ x ∧ ¬ x ≤ p.val

theorem one_or_none (weak : IsWeakPoint x)
    (unique : ∀ p q, Outside x p → Outside x q → p = q) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2 := by
  by_cases existsPoint : ∃ p, Outside x p
  · obtain ⟨p,hp⟩ := existsPoint
    exact weak_cover weak (.one p) (fun q l r =>
      Set.mem_singleton_iff.mpr (unique q p ⟨l,r⟩ hp))
  obtain ⟨p,_⟩ := (contractible_iff_id_nullhomotopic _).mp (link_core weak)
  exact weak_cover weak (.one p.ofLowerSet.val) (fun q l r =>
    (existsPoint ⟨q,l,r⟩).elim)

/-- If all vertices outside a weak point's comparable link are extremal
in the complement, failure of a first two-cover forces two minima or two
maxima outside. No bound on the ambient order is needed. -/
theorem extreme_cover (weak : IsWeakPoint x)
    (paths : ∀ a b : {p : P // p ≠ x}, (comparabilitySetoid _).r a b)
    (extremes : ∀ p, Outside x p → IsMin p ∨ IsMax p)
    (low : ∀ p q, Outside x p → Outside x q → IsMin p → IsMin q → p = q)
    (high : ∀ p q, Outside x p → Outside x q → IsMax p → IsMax q → p = q) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision {p : P // p ≠ x} 1)) 2 := by
  by_cases left : ∃ a, Outside x a ∧ IsMin a
  · obtain ⟨a,oa,ha⟩ := left
    by_cases right : ∃ b, Outside x b ∧ IsMax b
    · obtain ⟨b,ob,hb⟩ := right
      apply weak_cover weak (min_max_pair ha hb (paths a b))
      intro p l r
      have op : Outside x p := ⟨l,r⟩
      rcases extremes p op with hp | hp
      · exact Set.mem_insert_iff.mpr (Or.inl (low p a op oa hp ha))
      · exact Set.mem_insert_iff.mpr (Or.inr
          (Set.mem_singleton_iff.mpr (high p b op ob hp hb)))
    · have bot (p) (op : Outside x p) : IsMin p :=
        (extremes p op).resolve_right (fun h => right ⟨p,op,h⟩)
      exact one_or_none weak (fun p q op oq => low p q op oq (bot p op) (bot q oq))
  · have top (p) (op : Outside x p) : IsMax p :=
      (extremes p op).resolve_left (fun h => left ⟨p,op,h⟩)
    exact one_or_none weak (fun p q op oq => high p q op oq (top p op) (top q oq))

#print axioms two_with_centre
#print axioms min_max_pair
#print axioms one_or_none
#print axioms extreme_cover
end FiniteTopology.StarCover
