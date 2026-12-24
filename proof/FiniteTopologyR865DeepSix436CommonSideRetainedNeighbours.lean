module

public import FiniteTopologyR865DeepSix436CommonSideSharedPeaks

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436

open Topology ObstructionStructure
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

variable {P : Type*} [PartialOrder P] [Fintype P]

def retainedNeighbours (g : SharedPair436 P) [DecidableLT P] (a : Fin 6) : Finset (Fin 4) :=
  Finset.univ.filter fun k => k≠0 ∧ g.low k < g.peak a

theorem two_surviving_neighbours (g : SharedPair436 P) (clean : NoBeat P)
    (connected : ∀ p q, (comparabilitySetoid P).r p q)
    (link : ContractibleSpace (WithUpperSet g.CommonLink)) (peaks : (maxima P).card=6)
    (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (a : Fin 6) : ∃ k l : Fin 4, k≠l ∧ k≠0 ∧ l≠0 ∧ g.low k < g.peak a ∧ g.low l < g.peak a := by
  by_cases incident : g.low 0 < g.peak a
  · obtain ⟨i,ia⟩ := g.common_link_peaks_have_middle link incident
    obtain ⟨a',b',apart,left,right⟩ := g.two_peaks_above_all_middle clean peaks i
    have another : ∃ b : Fin 6, a≠b ∧ g.allMiddle i < g.peak b := by
      by_cases eq : a=a'
      · exact ⟨b',fun same => apart (eq.symm.trans same),right⟩
      · exact ⟨a',eq,left⟩
    obtain ⟨b,different,ib⟩ := another
    obtain ⟨l,lNe,lPartner,la,_⟩ := g.linked_peaks_share_outside_corner link peaks before different ia ib
    exact ⟨otherLow i,l,lPartner.symm,other_low_nonzero i,lNe,
      ((g.low_below_middle_iff i _).mpr (Or.inr rfl)).trans ia,la⟩
  · letI : Nontrivial P := ⟨⟨g.low 0,g.low 1,fun h => (by decide : (0:Fin 4)≠1) (g.low_inj h)⟩⟩
    have notMin : ¬ IsMin (g.peak a) := fun minimum =>
      not_isolated_of_connected (g.low 0) (fun p => connected p _) (g.peak a) ⟨minimum,g.maximum a⟩
    obtain ⟨p,q,different,pMinimal,qMinimal,pLower,qLower⟩ := exists_two_minima_below clean notMin
    have form (w : P) (minimal : IsMin w) (below : w < g.peak a) : ∃ j, j≠0 ∧ w=g.low j := by
      rcases g.common_roles w with ⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨b,rfl⟩
      · exact ⟨j,fun eq => incident (eq ▸ below),rfl⟩
      · have lower := g.common_below_middle i
        exact (lower.not_ge (minimal lower.le)).elim
      · exact (below.not_ge (g.maximum b below.le)).elim
    obtain ⟨k,kNe,rfl⟩ := form p pMinimal pLower
    obtain ⟨l,lNe,rfl⟩ := form q qMinimal qLower
    exact ⟨k,l,fun eq => different (congrArg g.low eq),kNe,lNe,pLower,qLower⟩

theorem shared_middle_equal_neighbours_when_sparse (g : SharedPair436 P) [DecidableLT P]
    (link : ContractibleSpace (WithUpperSet g.CommonLink)) (peaks : (maxima P).card=6)
    (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (sparse : ∀ a : Fin 6, (g.retainedNeighbours a).card ≤ 2)
    {i : Fin 2 ⊕ Unit} {a b : Fin 6} (toA : g.allMiddle i < g.peak a) (toB : g.allMiddle i < g.peak b) :
    g.retainedNeighbours a = g.retainedNeighbours b := by
  classical
  by_cases same : a=b
  · rw [same]
  obtain ⟨l,lNe,lPartner,la,lb⟩ := g.linked_peaks_share_outside_corner link peaks before same toA toB
  let keys : Finset (Fin 4) := {otherLow i,l}
  have keysSize : keys.card=2 := Finset.card_pair lPartner.symm
  have sub (j : Fin 6) (attached : g.allMiddle i < g.peak j) (outside : g.low l < g.peak j) :
      keys ⊆ g.retainedNeighbours j := by
    change ({otherLow i,l} : Finset (Fin 4)) ⊆ _
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,retainedNeighbours,
      Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨⟨other_low_nonzero i,((g.low_below_middle_iff i _).mpr (Or.inr rfl)).trans attached⟩,lNe,outside⟩
  have sameA := Finset.eq_of_subset_of_card_le (sub a toA la) (keysSize.symm ▸ sparse a)
  have sameB := Finset.eq_of_subset_of_card_le (sub b toB lb) (keysSize.symm ▸ sparse b)
  exact sameA.symm.trans sameB

theorem linked_peaks_equal_neighbours_when_sparse (g : SharedPair436 P) [DecidableLT P]
    (clean : NoBeat P) (link : ContractibleSpace (WithUpperSet g.CommonLink)) (peaks : (maxima P).card=6)
    (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (sparse : ∀ a : Fin 6, (g.retainedNeighbours a).card ≤ 2)
    {a b : Fin 6} (fromA : g.low 0 < g.peak a) (fromB : g.low 0 < g.peak b) :
    g.retainedNeighbours a = g.retainedNeighbours b := by
  classical
  have anchored (q : g.CommonLink) : ∃ i : Fin 6, q.val ≤ g.peak i := by
    rcases g.common_link_roles q with ⟨i,eq⟩ | ⟨i,eq⟩
    · obtain ⟨a,_,_,edge,_⟩ := g.two_peaks_above_all_middle clean peaks i
      exact ⟨a,eq.symm ▸ edge.le⟩
    · exact ⟨i,eq.le⟩
  choose assigned belowAssigned using anchored
  have fixed (q : g.CommonLink) {i : Fin 6} (eq : q.val=g.peak i) : assigned q=i := by
    have below : g.peak i ≤ g.peak (assigned q) := eq ▸ belowAssigned q
    exact g.peak_inj ((below.antisymm (g.maximum i below)).symm)
  let value (q : g.CommonLink) := g.retainedNeighbours (assigned q)
  have conserve {p q : g.CommonLink} (le : p≤q) : value p=value q := by
    rcases lt_or_eq_of_le le with edge | rfl
    · rcases g.common_link_roles p with ⟨i,eq⟩ | ⟨j,eq⟩
      · have strict : g.allMiddle i < q.val := eq ▸ edge
        obtain ⟨j,qEq⟩ := g.strict_above_middle_is_peak strict
        have pa : g.allMiddle i < g.peak (assigned p) :=
          lt_of_le_of_ne (eq ▸ belowAssigned p) (g.peak_ne_all_middle _ i).symm
        have qb : g.allMiddle i < g.peak (assigned q) := (fixed q qEq).symm ▸ (qEq ▸ strict)
        exact g.shared_middle_equal_neighbours_when_sparse link peaks before sparse pa qb
      · have max : IsMax p.val := eq.symm ▸ g.maximum j
        exact (edge.not_ge (max edge.le)).elim
    · rfl
  let p : g.CommonLink := ⟨g.peak a,fromA⟩
  let q : g.CommonLink := ⟨g.peak b,fromB⟩
  have equal := constant_of_contractible_upper_comparable link value conserve q p
  change g.retainedNeighbours (assigned p) = g.retainedNeighbours (assigned q) at equal
  rwa [fixed p rfl,fixed q rfl] at equal

#print axioms two_surviving_neighbours
#print axioms linked_peaks_equal_neighbours_when_sparse

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436
