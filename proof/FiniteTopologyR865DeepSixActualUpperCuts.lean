module

public import FiniteTopologyR865DeepSixSparseMiddleWeakMinima

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.LayerEndpoints

open Topology ObstructionStructure RepeatedMiddle

variable {P : Type*} [PartialOrder P] {m t h : Nat}

abbrev UpperCut (cut : P) := {q : P // cut<q}

theorem upper_cut_contractible (cut : P)
    (denied : ¬ ContractibleSpace (WithUpperSet {q : P // q<cut})) (weak : IsWeakPoint cut) :
    ContractibleSpace (WithUpperSet (UpperCut cut)) := by
  rcases weak with below | above
  · exact (denied below).elim
  · exact above

theorem upper_cut_roles (g : LayerEndpoints P m t h) {cut : P} (q : UpperCut cut) :
    (∃ j,q.val=g.mid j) ∨ ∃ a,q.val=g.peak a := by
  rcases g.roles q.val with ⟨l,eq⟩ | other
  · have min : IsMin q.val := eq.symm ▸ g.minLow l
    exact (q.property.not_ge (min q.property.le)).elim
  · exact other

theorem no_weak_cut_without_middle (g : LayerEndpoints P m t h) (clean : NoBeat P) (cut : P)
    (denied : ¬ ContractibleSpace (WithUpperSet {q : P // q<cut}))
    (none : ∀ j, ¬ cut<g.mid j) : ¬ IsWeakPoint (cut) := by
  intro weak
  apply (clean (cut)).1
  apply upBeat_of_contractible_antichain_link _ _ (upper_cut_contractible cut denied weak)
  intro p q le
  rcases g.upper_cut_roles p with ⟨j,eq⟩ | ⟨a,eq⟩
  · exact (none j (eq ▸ p.property)).elim
  · have max : IsMax p.val := eq.symm ▸ g.maxHigh a
    have order : p.val≤q.val := le
    exact Subtype.ext (order.antisymm (max order))

theorem upper_cut_peak_has_middle (g : LayerEndpoints P m t h) {cut : P} {a : Fin h}
    (denied : ¬ ContractibleSpace (WithUpperSet {q : P // q<cut}))
    (point : cut<g.peak a) (weak : IsWeakPoint cut)
    (aboveMiddle : ∃ j, cut<g.mid j) :
    ∃ j, cut<g.mid j ∧ g.mid j<g.peak a := by
  obtain ⟨anchor,here⟩ := aboveMiddle
  by_contra! none
  let p : UpperCut cut := ⟨g.peak a,point⟩
  let q : UpperCut cut := ⟨g.mid anchor,here⟩
  have isolated (u : UpperCut cut) (related : u≤p ∨ p≤u) : u=p := by
    apply Subtype.ext
    rcases related with before | after
    · change u.val≤g.peak a at before
      rcases lt_or_eq_of_le before with strict | eq
      · rcases g.upper_cut_roles u with ⟨j,eq⟩ | ⟨b,eq⟩
        · exact (none j (eq ▸ u.property) (eq ▸ strict)).elim
        · have max : IsMax u.val := eq.symm ▸ g.maxHigh b
          exact (strict.not_ge (max strict.le)).elim
      · exact eq
    · exact (g.maxHigh a after).antisymm after
  have same : q=p := eq_of_isolated_in_contractible_upper (upper_cut_contractible cut denied weak) p isolated q
  exact g.mid_ne_peak anchor a (congrArg Subtype.val same)

theorem no_weak_cut_with_least_middle (g : LayerEndpoints P m t h) (clean : NoBeat P) (cut : P)
    (denied : ¬ ContractibleSpace (WithUpperSet {q : P // q<cut}))
    (first : Fin t) (existsFirst : cut<g.mid first)
    (least : ∀ j, cut<g.mid j → g.mid first≤g.mid j) :
    ¬ IsWeakPoint (cut) := by
  intro weak
  apply (clean (cut)).1
  refine ⟨g.mid first,existsFirst,?_⟩
  intro p above
  let q : UpperCut cut := ⟨p,above⟩
  rcases g.upper_cut_roles q with ⟨j,eq⟩ | ⟨a,eq⟩
  · have jAbove : cut<g.mid j := eq ▸ above
    change p = g.mid j at eq
    rw [eq]
    exact least j jAbove
  · have aAbove : cut<g.peak a := eq ▸ above
    obtain ⟨j,jAbove,jBelow⟩ := g.upper_cut_peak_has_middle denied aAbove weak ⟨first,existsFirst⟩
    change p = g.peak a at eq
    rw [eq]
    exact (least j jAbove).trans jBelow.le

theorem cut_height_of_incomparable_middles (g : LayerEndpoints P m t h) {cut : P}
    (free : ∀ j k, cut<g.mid j → cut<g.mid k → ¬ g.mid j<g.mid k)
    {q p : UpperCut cut} (strict : q<p) : IsMin q ∧ ¬ IsMin p := by
  refine ⟨?_,fun minimum => strict.not_ge (minimum strict.le)⟩
  rcases g.upper_cut_roles q with ⟨j,eqQ⟩ | ⟨a,eqQ⟩
  · intro w le
    rcases lt_or_eq_of_le le with below | same
    · rcases g.upper_cut_roles w with ⟨k,eqW⟩ | ⟨a,eqW⟩
      · have actual : w.val<q.val := below
        exact (free k j (eqW ▸ w.property) (eqQ ▸ q.property) (eqW ▸ eqQ ▸ actual)).elim
      · have max : IsMax w.val := eqW.symm ▸ g.maxHigh a
        exact (below.not_ge (max below.le)).elim
    · exact same.ge
  · have max : IsMax q.val := eqQ.symm ▸ g.maxHigh a
    exact (strict.not_ge (max strict.le)).elim

theorem no_weak_cut_of_square (g : LayerEndpoints P m t h) {cut : P}
    (denied : ¬ ContractibleSpace (WithUpperSet {q : P // q<cut}))
    (free : ∀ j k, cut<g.mid j → cut<g.mid k → ¬ g.mid j<g.mid k)
    {j k : Fin t} (differentMiddle : j≠k) {a b : Fin h} (differentPeak : a≠b)
    (first : cut<g.mid j) (second : cut<g.mid k)
    (ja : g.mid j<g.peak a) (jb : g.mid j<g.peak b) (ka : g.mid k<g.peak a) (kb : g.mid k<g.peak b) :
    ¬ IsWeakPoint (cut) := by
  intro weak
  let p : UpperCut cut := ⟨g.mid j,first⟩
  let q : UpperCut cut := ⟨g.mid k,second⟩
  let u : UpperCut cut := ⟨g.peak a,first.trans ja⟩
  let v : UpperCut cut := ⟨g.peak b,first.trans jb⟩
  have middleApart : p≠q := fun eq => differentMiddle
    (Sum.inl.inj (Sum.inr.inj (g.labels.injective (congrArg Subtype.val eq))))
  have peaksApart : u≠v := fun eq => differentPeak
    (Sum.inr.inj (Sum.inr.inj (g.labels.injective (congrArg Subtype.val eq))))
  exact no_contractible_square_of_height_one (fun edge => g.cut_height_of_incomparable_middles free edge)
    middleApart peaksApart (show p<u from ja) (show p<v from jb) (show q<u from ka) (show q<v from kb)
    (upper_cut_contractible cut denied weak)

theorem lower_link_rejected_of_sparse_predecessors (g : LayerEndpoints P m t h)
    (clean : NoBeat P) (i : Fin t)
    (lowerUnique : ∀ j k, g.mid j<g.mid i → g.mid k<g.mid i → j=k) :
    ¬ ContractibleSpace (WithUpperSet {q : P // q<g.mid i}) := by
  intro lowContractible
  apply (clean (g.mid i)).2
  by_cases one : ∃ j, g.mid j<g.mid i
  · obtain ⟨j,jBelow⟩ := one
    let center : {q : P // q<g.mid i} := ⟨g.mid j,jBelow⟩
    have otherMinimal (q : {q : P // q<g.mid i}) (notCenter : q≠center) : IsMin q := by
      rcases g.roles q.val with ⟨l,eq⟩ | ⟨l,eq⟩ | ⟨a,eq⟩
      · have min : IsMin q.val := eq.symm ▸ g.minLow l
        intro p le
        exact min le
      · have actual : g.mid l<g.mid i := eq ▸ q.property
        exact (notCenter (Subtype.ext (eq.trans (congrArg g.mid (lowerUnique l j actual jBelow))))).elim
      · have max : IsMax q.val := eq.symm ▸ g.maxHigh a
        exact (q.property.not_ge (max q.property.le)).elim
    refine ⟨g.mid j,jBelow,?_⟩
    intro p enters
    exact all_below_unique_possible_nonminimum lowContractible center otherMinimal ⟨p,enters⟩
  · apply downBeat_of_contractible_antichain_link _ _ lowContractible
    intro p q le
    rcases g.roles q.val with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨a,eq⟩
    · have min : IsMin q.val := eq.symm ▸ g.minLow j
      have edge : p.val≤q.val := le
      exact Subtype.ext (edge.antisymm (min edge))
    · exact (one ⟨j,eq ▸ q.property⟩).elim
    · have max : IsMax q.val := eq.symm ▸ g.maxHigh a
      exact (q.property.not_ge (max q.property.le)).elim

theorem floor_of_blocked_all_lower_cuts (g : LayerEndpoints P m t h) [Fintype P]
    (blocksLow : ∀ i, ¬ IsWeakPoint (g.low i))
    (blocksMiddle : ∀ i, ¬ IsWeakPoint (g.mid i))
    (mark : P) (weak : IsWeakPoint mark) {a b : Nat}
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {q : P // q≠mark}) b) : a≤b+1 := by
  rcases g.roles mark with ⟨i,rfl⟩ | ⟨j,rfl⟩ | ⟨c,rfl⟩
  · exact (blocksLow i weak).elim
  · exact (blocksMiddle j weak).elim
  · have bound := ordinary_le_add_maximaAbove_of_deletion (g.peak c) before after
    simpa only [maximaAbove_card_of_isMax (g.maxHigh c)] using bound

#print axioms no_weak_cut_with_least_middle
#print axioms no_weak_cut_of_square
#print axioms lower_link_rejected_of_sparse_predecessors
#print axioms floor_of_blocked_all_lower_cuts

end FiniteTopology.R865DeepSixThreshold.LayerEndpoints
