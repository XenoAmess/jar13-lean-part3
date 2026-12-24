module

public import FiniteTopologyR865DeepSix436FlatExtraMinimumPeakSupport
public import FiniteTopologyR865DeepSixThreeMinimumOneMiddleCoverFloor
public import FiniteTopologyR865DeepSixOriginalMaximaAboveBound
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FlatExtra436

open Topology ObstructionStructure
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {P : Type*} [PartialOrder P] [Fintype P]

abbrev Deleted (g : FlatExtra436 P) (c : Fin 4) := {q : P // q≠g.low c}
abbrev Folded (g : FlatExtra436 P) (c : Fin 4) :=
  {q : g.Deleted c // ¬ ∃ i : Fin 2, q.val=g.mid i.castSucc}

def keptLow (g : FlatExtra436 P) {c j : Fin 4} (kept : j≠c) : g.Folded c :=
  ⟨⟨g.low j,fun h => kept (g.low_inj h)⟩,fun ⟨i,eq⟩ => g.mid_ne_low i.castSucc j eq.symm⟩

def keptPeak (g : FlatExtra436 P) (c : Fin 4) (a : Fin 6) : g.Folded c :=
  ⟨⟨g.peak a,g.peak_ne_low a c⟩,fun ⟨i,eq⟩ => g.peak_ne_mid a i.castSucc eq⟩

def keptThird (g : FlatExtra436 P) (c : Fin 4) : g.Folded c :=
  ⟨⟨g.mid 2,g.mid_ne_low 2 c⟩,fun ⟨i,eq⟩ => by
    have same := congrArg Fin.val (g.mid_inj eq)
    have bound := i.isLt
    change 2=i.val at same
    omega⟩

theorem fold_after_corner (g : FlatExtra436 P) {c d : Fin 4}
    (corner : c=0 ∨ c=1) (other : d=0 ∨ d=1) (different : c≠d)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet (g.Deleted c)) b) :
    HasCategoricalOpenCover (WithLowerSet (g.Folded c)) b := by
  classical
  let center := g.keptLow different.symm
  apply cover_of_folding_common_lower_corner (fun q : g.Deleted c => ∃ i : Fin 2,q.val=g.mid i.castSucc)
    center.val center.property ?_ ?_ cover
  · rintro q ⟨i,eq⟩
    change g.low d ≤ q.val
    exact eq.symm ▸ (g.corner_below_middle other i.castSucc).le
  · rintro p q kept ⟨i,eq⟩ ordered
    change p.val ≤ g.low d
    have below : p.val ≤ g.mid i.castSucc := eq ▸ ordered
    have strict := lt_of_le_of_ne below (fun same => kept ⟨i,same⟩)
    have allowed := (g.below_feet i _).mp strict
    rcases corner with rfl | rfl <;> rcases other with rfl | rfl
    · exact (different rfl).elim
    · exact (allowed.resolve_left p.property).le
    · exact (allowed.resolve_right p.property).le
    · exact (different rfl).elim

theorem folded_roles (g : FlatExtra436 P) {c : Fin 4} (q : g.Folded c) :
    IsMin q ∨ q=g.keptThird c ∨ IsMax q := by
  rcases g.roles q.val.val with ⟨i,matched⟩ | ⟨i,matched⟩ | ⟨a,matched⟩
  · apply Or.inl
    intro p le
    have min : IsMin q.val.val := matched.symm ▸ g.minimum i
    exact min le
  · fin_cases i
    · exact (q.property ⟨0,matched⟩).elim
    · exact (q.property ⟨1,matched⟩).elim
    · exact Or.inr (Or.inl (Subtype.ext (Subtype.ext matched)))
  · apply Or.inr
    apply Or.inr
    intro p le
    have max : IsMax q.val.val := matched.symm ▸ g.maximum a
    exact max le

theorem floor_after_corner (g : FlatExtra436 P) (clean : NoBeat P)
    (connected : ∀ p q, (comparabilitySetoid P).r p q)
    {c d : Fin 4} (corner : c=0 ∨ c=1) (other : d=0 ∨ d=1) (different : c≠d)
    (upper : ContractibleSpace (WithUpperSet (g.Link c)))
    (peaks : (maxima P).card=6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet (g.Deleted c)) b) : 4≤b := by
  classical
  let Q := g.Folded c
  let L := (Finset.univ : Finset (Fin 4)).erase c
  have three : L.card=3 := by simp [L]
  let label := L.orderIsoOfFin three
  let lo : Fin 3 ↪ Q := ⟨fun i => g.keptLow (Finset.ne_of_mem_erase (label i).property),
    fun _ _ h => label.injective (Subtype.ext (g.low_inj (congrArg (fun q : Q => q.val.val) h)))⟩
  let hi : Fin 6 ↪ Q := ⟨g.keptPeak c,fun _ _ h => g.peak_inj (congrArg (fun q : Q => q.val.val) h)⟩
  let special := g.keptThird c
  let chosen (j : Fin 4) (ne : j≠c) : L := ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩
  have getLow (j : Fin 4) (ne : j≠c) : lo (label.symm (chosen j ne)) = g.keptLow ne := by
    change g.keptLow (Finset.ne_of_mem_erase (label (label.symm (chosen j ne))).property) = g.keptLow ne
    apply Subtype.ext
    apply Subtype.ext
    change g.low (label (label.symm (chosen j ne))).val = g.low j
    rw [label.apply_symm_apply]
  have outside : (3:Fin 4)≠c := by rcases corner with rfl | rfl <;> decide
  let off := label.symm (chosen 3 outside)
  have offMid : ¬ lo off < special := by
    rw [show lo off = g.keptLow outside from getLow 3 outside]
    intro strict
    have forbidden : g.low 3 < g.mid 2 := strict
    obtain ⟨j,diff,eq⟩ := g.below_middle_is_low forbidden
    exact diff (g.low_inj eq).symm
  have specialNotMin : ¬ IsMin special := by
    have edge : g.keptLow different.symm < special := g.corner_below_middle other 2
    exact fun min => edge.not_ge (min edge.le)
  obtain ⟨a,e,apart,ma,me⟩ := g.two_peaks_above_middle clean 2
  have specialNotMax : ¬ IsMax special := by
    have edge : special<hi a := ma
    exact fun max => edge.not_ge (max edge.le)
  refine floor_of_two_peaks_above_middle_with_three_minima lo hi special g.folded_roles
    (fun i _ le => g.minimum (label i).val le) (fun i _ le => g.maximum i le)
    specialNotMin specialNotMax offMid ?_ ?_ apart ma me (g.fold_after_corner corner other different cover)
  · intro j
    obtain ⟨l,r,lr,lNe,rNe,lj,rj⟩ := g.peak_above_two_remaining_minima clean connected corner other different
      upper peaks before j
    let i := label.symm (chosen l lNe)
    let k := label.symm (chosen r rNe)
    refine ⟨i,k,fun eq => lr (congrArg Subtype.val (label.symm.injective eq)),?_,?_⟩
    · rw [show lo i = g.keptLow lNe from getLow l lNe]
      exact lj
    · rw [show lo k = g.keptLow rNe from getLow r rNe]
      exact rj
  · intro j upperMiddle i
    change g.low (label i).val < g.peak j
    generalize keep : (label i).val = l
    fin_cases l
    · exact ((g.below_third _).mpr (Or.inl rfl)).trans upperMiddle
    · exact ((g.below_third _).mpr (Or.inr (Or.inl rfl))).trans upperMiddle
    · exact ((g.below_third _).mpr (Or.inr (Or.inr rfl))).trans upperMiddle
    · exact g.third_peak_has_fourth_minimum clean corner upper peaks before upperMiddle

theorem no_lower_contractible_at_min (g : FlatExtra436 P) (c : Fin 4) :
    ¬ ContractibleSpace (WithUpperSet {p : P // p<g.low c}) := by
  intro lower
  obtain ⟨p,_⟩ := (contractible_iff_id_nullhomotopic _).mp lower
  exact p.ofUpperSet.property.not_ge (g.minimum c p.ofUpperSet.property.le)

theorem middle_not_weak (g : FlatExtra436 P) (clean : NoBeat P) (i : Fin 3) :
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

theorem low2_not_weak (g : FlatExtra436 P) (clean : NoBeat P) : ¬ IsWeakPoint (g.low 2) := by
  rintro (lower | upper)
  · exact g.no_lower_contractible_at_min 2 lower
  · have reference : g.low 2 < g.mid 2 := (g.below_third _).mpr (Or.inr (Or.inr rfl))
    have only {i : Fin 3} (strict : g.low 2 < g.mid i) : i=2 := by
      fin_cases i
      · exact (((g.below_feet 0 _).mp strict).elim
          (fun eq => (by decide : (2:Fin 4)≠0) (g.low_inj eq))
          (fun eq => (by decide : (2:Fin 4)≠1) (g.low_inj eq))).elim
      · exact (((g.below_feet 1 _).mp strict).elim
          (fun eq => (by decide : (2:Fin 4)≠0) (g.low_inj eq))
          (fun eq => (by decide : (2:Fin 4)≠1) (g.low_inj eq))).elim
      · rfl
    apply (clean (g.low 2)).1
    refine ⟨g.mid 2,reference,?_⟩
    intro p above
    let q : g.Link 2 := ⟨p,above⟩
    rcases g.corner_link_roles q with ⟨i,eq⟩ | ⟨a,eq⟩
    · have eqI := only (eq ▸ q.property)
      exact (eq.trans (congrArg g.mid eqI)).symm.le
    · have edge : g.low 2 < g.peak a := eq ▸ q.property
      obtain ⟨i,first,second⟩ := g.link_peak_has_middle upper reference edge
      have eqP : p=g.peak a := eq
      exact eqP.symm ▸ ((only first) ▸ second.le)

theorem low3_not_weak (g : FlatExtra436 P) (clean : NoBeat P) : ¬ IsWeakPoint (g.low 3) := by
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

theorem actual_floor (g : FlatExtra436 P) (clean : NoBeat P)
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
    · exact g.floor_after_corner clean connected (d:=1) (Or.inl rfl) (Or.inr rfl) (by decide) upper peaks before cover
    · exact g.floor_after_corner clean connected (d:=0) (Or.inr rfl) (Or.inl rfl) (by decide) upper peaks before cover
    · exact (g.low2_not_weak clean weak).elim
    · exact (g.low3_not_weak clean weak).elim
  · exact (g.middle_not_weak clean i weak).elim
  · have bound := ordinary_le_add_maximaAbove_of_deletion (g.peak a) before cover
    rw [maximaAbove_card_of_isMax (g.maximum a)] at bound
    omega

#print axioms floor_after_corner
#print axioms actual_floor

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FlatExtra436
