module

public import FiniteTopologyModernTwoStarsOfContractible

@[expose] public section

namespace FiniteTopology

open Topology ObstructionStructure

/-- In a contractible finite order, a vertex above the larger endpoint of
every strict comparison is a greatest element. -/
theorem greatest_of_contractible_upper_edges {P : Type*} [PartialOrder P] [Finite P]
    (contractible : ContractibleSpace (WithUpperSet P)) (cap : P)
    (ends : ∀ a b : P, a < b → b ≤ cap) :
    ∀ a : P, a ≤ cap := by
  intro a
  by_contra outside
  have isolated (b : P) (adjacent : a ≤ b ∨ b ≤ a) : a = b := by
    rcases adjacent with forward | backward
    · rcases lt_or_eq_of_le forward with strict | eq
      · exact False.elim (outside (strict.le.trans (ends a b strict)))
      · exact eq
    · rcases lt_or_eq_of_le backward with strict | eq
      · exact False.elim (outside (ends b a strict))
      · exact eq.symm
  exact outside (contractible_isolated_eq contractible a cap isolated).le

/-- If one dominated insertion yields a contractible strict lower link of a
non-beat point, and the parent has only one possible middle point, that
link is the union of two incomparable stars with a single common leaf. -/
theorem lower_link_after_dominated_insertion_is_two_stars {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (z : {p : P // p ≠ y})
    (only : ∀ u : {p : P // p ≠ y}, IsMiddle u → u = z)
    (dominated : BeatDominatedBy y x) (notBeat : ¬ DownBeat x)
    (contractible : ContractibleSpace (WithUpperSet {p : P // p < x})) :
    y < x ∧ z.val < x ∧ ¬ y ≤ z.val ∧ ¬ z.val ≤ y ∧
      (∀ p : P, p < x → p ≤ y ∨ p ≤ z.val) ∧
      (∃! p : P, p < y ∧ p < z.val) := by
  classical
  let L := {p : P // p < x}
  have markOff : x ≠ y := by
    rcases dominated with ⟨yx,_⟩ | ⟨xy,_⟩
    · exact yx.ne.symm
    · exact xy.ne
  have maxY (inLink : y < x) : IsMax (⟨y,inLink⟩ : L) := by
    intro w yw
    by_contra missing
    have step : y < w.val := lt_of_le_not_ge yw missing
    rcases dominated with ⟨_,least⟩ | ⟨xy,_⟩
    · exact w.property.not_ge (least w.val step)
    · exact inLink.not_ge xy.le
  have endpoints {p q : L} (pq : p < q) : q.val = y ∨ q.val = z.val := by
    by_cases hy : q.val = y
    · exact Or.inl hy
    have hp : p.val ≠ y := by
      intro equal
      have inLink : y < x := equal ▸ p.property
      have ordered : y < q.val := equal ▸ (show p.val < q.val from pq)
      exact (maxY inLink).not_lt (show (⟨y,inLink⟩ : L) < q from ordered)
    let a : {p : P // p ≠ y} := ⟨p.val,hp⟩
    let b : {p : P // p ≠ y} := ⟨q.val,hy⟩
    let mark : {p : P // p ≠ y} := ⟨x,markOff⟩
    have middleQ : IsMiddle b := ⟨fun low => low.not_lt (show a < b from pq),
      fun high => high.not_lt (show b < mark from q.property)⟩
    exact Or.inr (congrArg Subtype.val (only b middleQ))
  have missingGreatest (cap : L) (rules : ∀ a b : L, a < b → b ≤ cap) : False :=
    notBeat ⟨cap.val,cap.property,fun a ha =>
      greatest_of_contractible_upper_edges contractible cap rules (⟨a,ha⟩ : L)⟩
  have hasY : y < x := by
    by_contra out
    by_cases hz : z.val < x
    · apply missingGreatest (⟨z.val,hz⟩ : L)
      intro a b lt
      rcases endpoints lt with equal | equal
      · exact False.elim (out (equal ▸ b.property))
      · exact equal.le
    · letI := contractible
      obtain ⟨r⟩ : Nonempty (WithUpperSet L) := inferInstance
      apply missingGreatest (WithUpperSet.ofUpperSet r)
      intro a b lt
      rcases endpoints lt with eq | eq
      · exact False.elim (out (eq ▸ b.property))
      · exact False.elim (hz (eq ▸ b.property))
  have hasZ : z.val < x := by
    by_contra missing
    apply missingGreatest (⟨y,hasY⟩ : L)
    intro a b lt
    rcases endpoints lt with eq | eq
    · exact eq.le
    · exact False.elim (missing (eq ▸ b.property))
  let a : L := ⟨y,hasY⟩
  let b : L := ⟨z.val,hasZ⟩
  have offA : ¬ y ≤ z.val := fun h => z.property ((maxY hasY).eq_of_le (show a ≤ b from h) |>
    congrArg Subtype.val |> Eq.symm)
  have offB : ¬ z.val ≤ y := by
    intro above
    apply missingGreatest a
    intro p q lt
    rcases endpoints lt with eq | eq
    · exact eq.le
    · change q.val ≤ y
      exact eq.symm ▸ above
  have ends (p q : L) (pq : p < q) : q = a ∨ q = b :=
    (endpoints pq).imp Subtype.ext Subtype.ext
  obtain ⟨covers,⟨center,both,unique⟩⟩ :=
    two_stars_of_contractible (show ¬ a ≤ b from offA) (show ¬ b ≤ a from offB) ends contractible
  refine ⟨hasY,hasZ,offA,offB,fun p hx => covers (⟨p,hx⟩ : L),center.val,both,?_⟩
  intro q hq
  exact congrArg Subtype.val (unique (⟨q,hq.1.trans hasY⟩ : L) hq)

#print axioms greatest_of_contractible_upper_edges
#print axioms lower_link_after_dominated_insertion_is_two_stars

end FiniteTopology