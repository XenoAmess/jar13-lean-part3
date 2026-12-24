module

public import FiniteTopologyR865DeepSix436SharedSupportFourPeakFloor
public import FiniteTopologyR865DeepSixOriginalMaximaAboveBound
import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436

open Topology ObstructionStructure

theorem floor_of_repeated_support_foot_maximaAbove {P : Type*} [PartialOrder P] [Fintype P]
    (g : SharedPair436 P) (link : ContractibleSpace (WithUpperSet g.Link))
    (peaks : (maxima P).card=6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (i : Fin 2) (many : 4 ≤ (maximaAbove (g.foot i)).card) {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet g.MarkDeleted) b) : 4 ≤ b := by
  classical
  let peakLabels : Fin 6 ↪ P := ⟨g.peak,g.peak_inj⟩
  let roster : Finset P := Finset.univ.map peakLabels
  have rosterCard : roster.card=6 := by simp [roster]
  have subset : roster ⊆ maxima P := by
    intro q hit
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hit
    exact mem_maxima.mpr (g.maximum j)
  have every : roster = maxima P := Finset.eq_of_subset_of_card_le subset (by rw [rosterCard,peaks])
  let above := (Finset.univ : Finset (Fin 6)).filter (fun j => g.foot i < g.peak j)
  have exactPeaks : above.map peakLabels = maximaAbove (g.foot i) := by
    ext q
    constructor
    · intro listed
      obtain ⟨j,member,rfl⟩ := Finset.mem_map.mp listed
      exact (mem_maximaAbove _ _).mpr ⟨g.maximum j,(Finset.mem_filter.mp member).2.le⟩
    · intro included
      obtain ⟨isPeak, relation⟩ := (mem_maximaAbove _ _).mp included
      have qListed : q ∈ roster := every.symm ▸ mem_maxima.mpr isPeak
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp qListed
      exact Finset.mem_map.mpr ⟨j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne relation (g.peak_ne_foot j i).symm⟩,rfl⟩
  have enough : Fintype.card (Fin 4) ≤ Fintype.card above := by
    rw [← exactPeaks,Finset.card_map] at many
    simpa only [Fintype.card_fin,Fintype.card_coe] using many
  obtain ⟨choose⟩ := Function.Embedding.nonempty_of_card_le enough
  exact g.floor_of_repeated_support_foot_with_four_peaks link peaks before i
    (choose.trans (Function.Embedding.subtype (·∈above)))
    (fun j => (Finset.mem_filter.mp (choose j).property).2) cover

#print axioms floor_of_repeated_support_foot_maximaAbove

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436
