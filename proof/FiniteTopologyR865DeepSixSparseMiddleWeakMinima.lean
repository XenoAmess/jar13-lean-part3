module

public import FiniteTopologyR865DeepSixSparseMiddleNonweak

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.LayerEndpoints

open Topology ObstructionStructure RepeatedMiddle

variable {P : Type*} [PartialOrder P] {m t h : Nat}

abbrev Link (g : LayerEndpoints P m t h) (i : Fin m) := {q : P // g.low i<q}

theorem upper_link (g : LayerEndpoints P m t h) (i : Fin m) (weak : IsWeakPoint (g.low i)) :
    ContractibleSpace (WithUpperSet (g.Link i)) := by
  rcases weak with below | above
  · obtain ⟨z,_⟩ := (contractible_iff_id_nullhomotopic _).mp below
    have strict := z.ofUpperSet.property
    exact (strict.not_ge (g.minLow i strict.le)).elim
  · exact above

theorem link_roles (g : LayerEndpoints P m t h) {i : Fin m} (q : g.Link i) :
    (∃ j,q.val=g.mid j) ∨ ∃ a,q.val=g.peak a := by
  rcases g.roles q.val with ⟨l,eq⟩ | other
  · have min : IsMin q.val := eq.symm ▸ g.minLow l
    exact (q.property.not_ge (min q.property.le)).elim
  · exact other

theorem no_weak_without_middle (g : LayerEndpoints P m t h) (clean : NoBeat P) (i : Fin m)
    (none : ∀ j, ¬ g.low i<g.mid j) : ¬ IsWeakPoint (g.low i) := by
  intro weak
  apply (clean (g.low i)).1
  apply upBeat_of_contractible_antichain_link _ _ (g.upper_link i weak)
  intro p q le
  rcases g.link_roles p with ⟨j,eq⟩ | ⟨a,eq⟩
  · exact (none j (eq ▸ p.property)).elim
  · have max : IsMax p.val := eq.symm ▸ g.maxHigh a
    have order : p.val≤q.val := le
    exact Subtype.ext (order.antisymm (max order))

theorem linked_peak_has_middle (g : LayerEndpoints P m t h) {i : Fin m} {a : Fin h}
    (point : g.low i<g.peak a) (weak : IsWeakPoint (g.low i))
    (aboveMiddle : ∃ j, g.low i<g.mid j) :
    ∃ j, g.low i<g.mid j ∧ g.mid j<g.peak a := by
  obtain ⟨anchor,here⟩ := aboveMiddle
  by_contra! none
  let p : g.Link i := ⟨g.peak a,point⟩
  let q : g.Link i := ⟨g.mid anchor,here⟩
  have isolated (u : g.Link i) (related : u≤p ∨ p≤u) : u=p := by
    apply Subtype.ext
    rcases related with before | after
    · change u.val≤g.peak a at before
      rcases lt_or_eq_of_le before with strict | eq
      · rcases g.link_roles u with ⟨j,eq⟩ | ⟨b,eq⟩
        · exact (none j (eq ▸ u.property) (eq ▸ strict)).elim
        · have max : IsMax u.val := eq.symm ▸ g.maxHigh b
          exact (strict.not_ge (max strict.le)).elim
      · exact eq
    · exact (g.maxHigh a after).antisymm after
  have same : q=p := eq_of_isolated_in_contractible_upper (g.upper_link i weak) p isolated q
  exact g.mid_ne_peak anchor a (congrArg Subtype.val same)

theorem no_weak_with_least_middle (g : LayerEndpoints P m t h) (clean : NoBeat P) (i : Fin m)
    (first : Fin t) (existsFirst : g.low i<g.mid first)
    (least : ∀ j, g.low i<g.mid j → g.mid first≤g.mid j) :
    ¬ IsWeakPoint (g.low i) := by
  intro weak
  apply (clean (g.low i)).1
  refine ⟨g.mid first,existsFirst,?_⟩
  intro p above
  let q : g.Link i := ⟨p,above⟩
  rcases g.link_roles q with ⟨j,eq⟩ | ⟨a,eq⟩
  · have jAbove : g.low i<g.mid j := eq ▸ above
    change p = g.mid j at eq
    rw [eq]
    exact least j jAbove
  · have aAbove : g.low i<g.peak a := eq ▸ above
    obtain ⟨j,jAbove,jBelow⟩ := g.linked_peak_has_middle aAbove weak ⟨first,existsFirst⟩
    change p = g.peak a at eq
    rw [eq]
    exact (least j jAbove).trans jBelow.le

theorem link_height_of_incomparable_middles (g : LayerEndpoints P m t h) {i : Fin m}
    (free : ∀ j k, g.low i<g.mid j → g.low i<g.mid k → ¬ g.mid j<g.mid k)
    {q p : g.Link i} (strict : q<p) : IsMin q ∧ ¬ IsMin p := by
  refine ⟨?_,fun minimum => strict.not_ge (minimum strict.le)⟩
  rcases g.link_roles q with ⟨j,eqQ⟩ | ⟨a,eqQ⟩
  · intro w le
    rcases lt_or_eq_of_le le with below | same
    · rcases g.link_roles w with ⟨k,eqW⟩ | ⟨a,eqW⟩
      · have actual : w.val<q.val := below
        exact (free k j (eqW ▸ w.property) (eqQ ▸ q.property) (eqW ▸ eqQ ▸ actual)).elim
      · have max : IsMax w.val := eqW.symm ▸ g.maxHigh a
        exact (below.not_ge (max below.le)).elim
    · exact same.ge
  · have max : IsMax q.val := eqQ.symm ▸ g.maxHigh a
    exact (strict.not_ge (max strict.le)).elim

theorem no_weak_of_square_on_incomparable_middle_link (g : LayerEndpoints P m t h) {i : Fin m}
    (free : ∀ j k, g.low i<g.mid j → g.low i<g.mid k → ¬ g.mid j<g.mid k)
    {j k : Fin t} (differentMiddle : j≠k) {a b : Fin h} (differentPeak : a≠b)
    (first : g.low i<g.mid j) (second : g.low i<g.mid k)
    (ja : g.mid j<g.peak a) (jb : g.mid j<g.peak b) (ka : g.mid k<g.peak a) (kb : g.mid k<g.peak b) :
    ¬ IsWeakPoint (g.low i) := by
  intro weak
  let p : g.Link i := ⟨g.mid j,first⟩
  let q : g.Link i := ⟨g.mid k,second⟩
  let u : g.Link i := ⟨g.peak a,first.trans ja⟩
  let v : g.Link i := ⟨g.peak b,first.trans jb⟩
  have middleApart : p≠q := fun eq => differentMiddle
    (Sum.inl.inj (Sum.inr.inj (g.labels.injective (congrArg Subtype.val eq))))
  have peaksApart : u≠v := fun eq => differentPeak
    (Sum.inr.inj (Sum.inr.inj (g.labels.injective (congrArg Subtype.val eq))))
  exact no_contractible_square_of_height_one (fun edge => g.link_height_of_incomparable_middles free edge)
    middleApart peaksApart (show p<u from ja) (show p<v from jb) (show q<u from ka) (show q<v from kb)
    (g.upper_link i weak)

theorem floor_of_blocked_low_and_sparse_middle (g : LayerEndpoints P m t h) [Fintype P]
    (clean : NoBeat P) (blocks : ∀ i, ¬ IsWeakPoint (g.low i))
    (lowerUnique : ∀ i j k, g.mid j<g.mid i → g.mid k<g.mid i → j=k)
    (upperUnique : ∀ i j k, g.mid i<g.mid j → g.mid i<g.mid k → j=k)
    (mark : P) (weak : IsWeakPoint mark) {a b : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {q : P // q≠mark}) b) : a≤b+1 := by
  rcases g.roles mark with ⟨i,rfl⟩ | ⟨j,rfl⟩ | ⟨c,rfl⟩
  · exact (blocks i weak).elim
  · exact (g.no_weak_sparse_middle clean j (lowerUnique j) (upperUnique j) weak).elim
  · have bound := ordinary_le_add_maximaAbove_of_deletion (g.peak c) before after
    simpa only [maximaAbove_card_of_isMax (g.maxHigh c)] using bound

#print axioms no_weak_with_least_middle
#print axioms no_weak_of_square_on_incomparable_middle_link
#print axioms floor_of_blocked_low_and_sparse_middle

end FiniteTopology.R865DeepSixThreshold.LayerEndpoints