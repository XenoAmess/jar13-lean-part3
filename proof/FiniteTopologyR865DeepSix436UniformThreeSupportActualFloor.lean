module

public import FiniteTopologyR865DeepSix436UniformThreeSupportPeakStructure
public import FiniteTopologyR865DeepSixThreeMinimumMiddleAntichainFloor
public import FiniteTopologyR865DeepSixOriginalMaximaAboveBound
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.UniformThreeSupport436

open Topology ObstructionStructure
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

variable {P : Type*} [PartialOrder P] [Fintype P]

abbrev Deleted (g : UniformThreeSupport436 P) (c : Fin 4) := {q : P // q≠g.low c}

private theorem floor_after_supported_minimum (g : UniformThreeSupport436 P) (clean : NoBeat P)
    (connected : ∀ p q, (comparabilitySetoid P).r p q)
    {c d : Fin 4} (corner : c≠3) (other : d≠3) (different : c≠d)
    (upper : ContractibleSpace (WithUpperSet (g.Link c)))
    (peaks : (maxima P).card=6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet (g.Deleted c)) b) : 4≤b := by
  classical
  let Q := g.Deleted c
  let L := (Finset.univ : Finset (Fin 4)).erase c
  have three : L.card=3 := by simp [L]
  let label := L.orderIsoOfFin three
  let lo : Fin 3 ↪ Q := ⟨fun i => ⟨g.low (label i).val,fun eq =>
    Finset.ne_of_mem_erase (label i).property (g.low_inj eq)⟩,
    fun _ _ eq => label.injective (Subtype.ext (g.low_inj (congrArg Subtype.val eq)))⟩
  let hi : Fin 6 ↪ Q := ⟨fun a => ⟨g.peak a,g.peak_ne_low a c⟩,
    fun _ _ eq => g.peak_inj (congrArg Subtype.val eq)⟩
  let middle (q : Q) := ∃ i : Fin 3, q.val=g.mid i
  let choose (j : Fin 4) (ne : j≠c) : L := ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩
  have getLow (j : Fin 4) (ne : j≠c) : (lo (label.symm (choose j ne))).val = g.low j := by
    change g.low (label (label.symm (choose j ne))).val = g.low j
    rw [label.apply_symm_apply]
  have minimum (i : Fin 3) : IsMin (lo i) := fun _ h => g.minimum (label i).val h
  have maximum (a : Fin 6) : IsMax (hi a) := fun _ h => g.maximum a h
  have roles (q : Q) : IsMin q ∨ middle q ∨ IsMax q := by
    rcases g.roles q.val with ⟨l,eq⟩ | middleRole | ⟨a,eq⟩
    · have h : IsMin q.val := eq.symm ▸ g.minimum l
      exact Or.inl (fun _ le => h le)
    · exact Or.inr (Or.inl middleRole)
    · have h : IsMax q.val := eq.symm ▸ g.maximum a
      exact Or.inr (Or.inr (fun _ le => h le))
  have notMin (q : Q) (inc : middle q) : ¬ IsMin q := by
    obtain ⟨i,eq⟩ := inc
    let low : Q := ⟨g.low d,fun h => different.symm (g.low_inj h)⟩
    have edge : low.val < q.val := eq.symm ▸ g.corner_below_middle other i
    exact fun min => edge.not_ge (min edge.le)
  have notMax (q : Q) (inc : middle q) : ¬ IsMax q := by
    obtain ⟨i,eq⟩ := inc
    obtain ⟨a,_,_,above,_⟩ := g.two_peaks_above_middle clean i
    have edge : q.val < (hi a).val := eq.symm ▸ above
    exact fun max => edge.not_ge (max edge.le)
  have apart {p q : Q} (fromP : middle p) (fromQ : middle q) : ¬ p<q := by
    intro edge
    obtain ⟨i,eqP⟩ := fromP
    obtain ⟨j,eqQ⟩ := fromQ
    have actual : p.val < q.val := edge
    have between : g.mid i < g.mid j := eqP ▸ (eqQ ▸ actual)
    obtain ⟨l,_,bad⟩ := g.below_middle_is_low between
    exact g.mid_ne_low i l bad
  let outside := label.symm (choose 3 corner.symm)
  have off (q : Q) (inc : middle q) : ¬ lo outside<q := by
    obtain ⟨i,eq⟩ := inc
    intro edge
    have outsideLow : (lo outside).val=g.low 3 := getLow 3 corner.symm
    have actual : (lo outside).val < q.val := edge
    have impossible : g.low 3 < g.mid i := outsideLow ▸ (eq ▸ actual)
    obtain ⟨l,ne,bad⟩ := g.below_middle_is_low impossible
    exact ne (g.low_inj bad).symm
  have each (a : Fin 6) : ∃ l r : Fin 3, l≠r ∧ lo l < hi a ∧ lo r < hi a := by
    obtain ⟨l,r,lr,lNe,rNe,la,ra⟩ := g.peak_above_two_remaining_minima clean connected corner other different
      upper peaks before a
    let i := label.symm (choose l lNe)
    let j := label.symm (choose r rNe)
    refine ⟨i,j,fun eq => lr (congrArg Subtype.val (label.symm.injective eq)),?_,?_⟩
    · change (lo i).val < g.peak a
      rw [getLow l lNe]
      exact la
    · change (lo j).val < g.peak a
      rw [getLow r rNe]
      exact ra
  have all (a : Fin 6) (hit : ∃ q : Q, middle q ∧ q < hi a) (l : Fin 3) : lo l < hi a := by
    obtain ⟨q,⟨j,eq⟩,edge⟩ := hit
    have actual : q.val < g.peak a := edge
    have under : g.mid j < g.peak a := eq ▸ actual
    change g.low (label l).val < g.peak a
    by_cases inside : (label l).val=3
    · exact inside.symm ▸ g.incident_peak_has_fourth_minimum clean corner upper peaks before under
    · exact (g.corner_below_middle inside j).trans under
  obtain ⟨a,e,ne,ma,me⟩ := g.two_peaks_above_middle clean 0
  let markMiddle : Q := ⟨g.mid 0,g.mid_ne_low 0 c⟩
  exact floor_of_incident_peaks_over_middle_antichain lo hi middle roles minimum maximum notMin notMax
    apart outside off each all ne ⟨markMiddle,⟨0,rfl⟩,ma⟩ ⟨markMiddle,⟨0,rfl⟩,me⟩ cover

private theorem no_lower_contractible_at_min (g : UniformThreeSupport436 P) (c : Fin 4) :
    ¬ ContractibleSpace (WithUpperSet {p : P // p<g.low c}) := by
  intro lower
  obtain ⟨p,_⟩ := (contractible_iff_id_nullhomotopic _).mp lower
  exact p.ofUpperSet.property.not_ge (g.minimum c p.ofUpperSet.property.le)

private theorem middle_not_weak (g : UniformThreeSupport436 P) (clean : NoBeat P) (i : Fin 3) :
    ¬ IsWeakPoint (g.mid i) := by
  rintro (lower | upper)
  · apply (clean (g.mid i)).2
    apply downBeat_of_contractible_antichain_link _ _ lower
    intro p q le
    have order : p.val≤q.val := le
    obtain ⟨j,_,eq⟩ := g.below_middle_is_low q.property
    have min : IsMin q.val := eq.symm ▸ g.minimum j
    exact Subtype.ext (order.antisymm (min order))
  · apply (clean (g.mid i)).1
    apply upBeat_of_contractible_antichain_link _ _ upper
    intro p q le
    have order : p.val≤q.val := le
    obtain ⟨j,eq⟩ := g.above_middle_is_peak p.property
    have max : IsMax p.val := eq.symm ▸ g.maximum j
    exact Subtype.ext (order.antisymm (max order))

private theorem low3_not_weak (g : UniformThreeSupport436 P) (clean : NoBeat P) : ¬ IsWeakPoint (g.low 3) := by
  rintro (lower | upper)
  · exact g.no_lower_contractible_at_min 3 lower
  · apply (clean (g.low 3)).1
    apply upBeat_of_contractible_antichain_link _ _ upper
    intro p q le
    have order : p.val≤q.val := le
    rcases g.corner_link_roles p with ⟨i,eq⟩ | ⟨a,eq⟩
    · obtain ⟨j,ne,forbidden⟩ := g.below_middle_is_low (eq ▸ p.property)
      exact (ne (g.low_inj forbidden).symm).elim
    · have max : IsMax p.val := eq.symm ▸ g.maximum a
      exact Subtype.ext (order.antisymm (max order))

theorem actual_floor (g : UniformThreeSupport436 P) (clean : NoBeat P)
    (connected : ∀ p q, (comparabilitySetoid P).r p q)
    (peaks : (maxima P).card=6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (mark : P) (weak : IsWeakPoint mark) {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet {q : P // q≠mark}) b) : 4≤b := by
  rcases g.roles mark with ⟨c,rfl⟩ | ⟨i,rfl⟩ | ⟨a,rfl⟩
  · have upper : ContractibleSpace (WithUpperSet (g.Link c)) := by
      rcases weak with lower | upper
      · exact (g.no_lower_contractible_at_min c lower).elim
      · exact upper
    fin_cases c
    · exact g.floor_after_supported_minimum clean connected (d:=1) (by decide) (by decide) (by decide) upper peaks before cover
    · exact g.floor_after_supported_minimum clean connected (d:=0) (by decide) (by decide) (by decide) upper peaks before cover
    · exact g.floor_after_supported_minimum clean connected (d:=0) (by decide) (by decide) (by decide) upper peaks before cover
    · exact (g.low3_not_weak clean weak).elim
  · exact (g.middle_not_weak clean i weak).elim
  · have bound := ordinary_le_add_maximaAbove_of_deletion (g.peak a) before cover
    rw [maximaAbove_card_of_isMax (g.maximum a)] at bound
    omega

#print axioms actual_floor

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.UniformThreeSupport436
