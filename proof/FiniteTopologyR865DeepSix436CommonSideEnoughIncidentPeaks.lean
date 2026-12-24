module

public import FiniteTopologyR865DeepSix436CommonSideRetainedNeighbours

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436

open Topology ObstructionStructure
open scoped BigOperators
set_option maxRecDepth 22000
set_option maxHeartbeats 2300000

variable {P : Type*} [PartialOrder P] [Fintype P]

def commonIncidentPeaks (g : SharedPair436 P) [DecidableLT P] : Finset (Fin 6) :=
  Finset.univ.filter fun a => g.low 0 < g.peak a

theorem four_incident_peaks_at_common_side (g : SharedPair436 P) [DecidableLT P] (clean : NoBeat P)
    (link : ContractibleSpace (WithUpperSet g.CommonLink)) (peaks : (maxima P).card=6) :
    4 ≤ g.commonIncidentPeaks.card := by
  classical
  let Q := g.CommonLink
  let mid : (Fin 2 ⊕ Unit) ↪ Q := ⟨fun i => ⟨g.allMiddle i,g.common_below_middle i⟩,
    fun _ _ eq => g.all_middle_inj (congrArg Subtype.val eq)⟩
  let peak : g.commonIncidentPeaks ↪ Q := ⟨fun a => ⟨g.peak a.val,(Finset.mem_filter.mp a.property).2⟩,
    fun _ _ eq => Subtype.ext (g.peak_inj (congrArg Subtype.val eq))⟩
  let L := Finset.univ.map mid
  let H := Finset.univ.map peak
  have three : L.card=3 := by simp [L,Fintype.card_sum]
  have high : H.card=g.commonIncidentPeaks.card := by simp [H]
  have disjoint : Disjoint L H := by
    apply Finset.disjoint_left.mpr
    intro q inL inH
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp inL
    obtain ⟨a,_,same⟩ := Finset.mem_map.mp inH
    exact g.peak_ne_all_middle a.val i (congrArg Subtype.val same)
  let label (i : Fin 2 ⊕ Unit) (a : Fin 6) (edge : g.allMiddle i < g.peak a) : g.commonIncidentPeaks :=
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(g.common_below_middle i).trans edge⟩⟩
  have each (q : Q) (included : q∈L) : 2 ≤ (H.filter fun p => q<p).card := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp included
    obtain ⟨a,b,ab,ha,hb⟩ := g.two_peaks_above_all_middle clean peaks i
    let u := peak (label i a ha)
    let v := peak (label i b hb)
    have distinct : u≠v := fun eq => ab (g.peak_inj (congrArg Subtype.val eq))
    have contained : ({u,v} : Finset Q) ⊆ H.filter (fun p => mid i < p) := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_filter]
      exact ⟨⟨Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩,ha⟩,
        ⟨Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩,hb⟩⟩
    simpa only [Finset.card_pair distinct] using Finset.card_le_card contained
  have sumBound := Finset.sum_le_sum (s := L) each
  simp only [Finset.sum_const,smul_eq_mul,three] at sumBound
  have height : HeightLEOne Q := fun _ _ _ ab bc => (g.common_link_height ab).2 (g.common_link_height bc).1
  have outcome := categorical_incidence_count_lt height
    (FourMinimumLayout.categorical_universe_of_contractible ((contractible_upperSet_iff_lowerSet Q).mp link))
    L H (Finset.card_pos.mp (by omega)) disjoint (by simp)
  have count : ((L.product H).filter fun p => p.1<p.2).card =
      ∑ i ∈ L, (H.filter fun p => i<p).card := incidence_count_from_lower L H
  rw [count,Finset.card_union_of_disjoint disjoint,three,high] at outcome
  omega

#print axioms four_incident_peaks_at_common_side

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436
