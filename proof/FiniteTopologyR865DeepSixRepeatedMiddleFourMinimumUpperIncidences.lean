module

public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumPeakAttachment
public import FiniteTopologyR865DeepSixRepeatedMiddleCoverIncidenceBound
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FourMinimumLayout

open Topology ObstructionStructure

set_option maxRecDepth 22000
set_option maxHeartbeats 1700000

variable {P : Type*} [PartialOrder P] [Fintype P]

def incidentPeaks (g : FourMinimumLayout P) (i : Fin 4) [DecidablePred fun a => g.low i < g.peak a] :
    Finset (Fin 6) := Finset.univ.filter fun a => g.low i < g.peak a

theorem two_peaks_above_each_mid (g : FourMinimumLayout P) (clean : NoBeat P) (j : Fin 3) :
    ∃ a b : Fin 6, b ≠ a ∧ g.mid j < g.peak a ∧ g.mid j < g.peak b := by
  have above : ∃ p, g.mid j < p := by
    by_contra! none
    apply g.middle_not_max j
    intro q le
    exact (lt_or_eq_of_le le).elim (fun strict => (none q strict).elim) Eq.ge
  obtain ⟨p,h⟩ := above
  obtain ⟨a,rfl⟩ := g.above_mid_is_peak h
  obtain ⟨b,distinct,hb⟩ := g.some_other_peak_above_mid clean h
  exact ⟨a,b,distinct,h,hb⟩

theorem categorical_universe_of_contractible {X : Type*} [TopologicalSpace X]
    (contractible : ContractibleSpace X) : IsCategoricalOpen (Set.univ : Set X) := by
  obtain ⟨x,homotopy⟩ := (contractible_iff_id_nullhomotopic _).mp contractible
  let into : C((Set.univ : Set X), X) := ⟨Subtype.val,continuous_subtype_val⟩
  refine ⟨isOpen_univ,x,?_⟩
  exact (ContinuousMap.Homotopic.refl into).hcomp homotopy

theorem four_peaks_incident_to_weak_corner (g : FourMinimumLayout P) (clean : NoBeat P)
    {i : Fin 4} (corner : i=0 ∨ i=1)
    [DecidablePred fun a => g.low i < g.peak a]
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i))) :
    4 ≤ (g.incidentPeaks i).card := by
  classical
  let Q := g.UpperOfCorner i
  have height : HeightLEOne Q := by
    intro a b c ab bc
    exact (g.upper_of_corner_height_one i ab).2 (g.upper_of_corner_height_one i bc).1
  let lows : Fin 3 ↪ Q := ⟨fun j => ⟨g.mid j,g.corner_below_mid corner j⟩,
    fun _ _ h => g.mid_injective (congrArg Subtype.val h)⟩
  let highs : (g.incidentPeaks i) ↪ Q :=
    ⟨fun a => ⟨g.peak a.val,(Finset.mem_filter.mp a.property).2⟩,fun _ _ h =>
      Subtype.ext (g.peak_injective (congrArg Subtype.val h))⟩
  let L : Finset Q := Finset.univ.map lows
  let H : Finset Q := Finset.univ.map highs
  have lowerCard : L.card=3 := by simp [L]
  have upperCard : H.card=(g.incidentPeaks i).card := by simp [H]
  have disjoint : Disjoint L H := by
    apply Finset.disjoint_left.mpr
    intro q inL inH
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp inL
    obtain ⟨y,_,eq⟩ := Finset.mem_map.mp inH
    exact g.peak_ne_mid y.val x (congrArg Subtype.val eq)
  have degree j := g.two_peaks_above_each_mid clean j
  choose first second distinct aboveFirst aboveSecond using degree
  let tipChoice (j : Fin 3) (side : Fin 2) : Fin 6 := if side=0 then first j else second j
  have attach (j : Fin 3) (side : Fin 2) : g.mid j < g.peak (tipChoice j side) := by
    fin_cases side
    · simpa [tipChoice] using aboveFirst j
    · simpa [tipChoice] using aboveSecond j
  let stored (j : Fin 3) (side : Fin 2) : g.incidentPeaks i :=
    ⟨tipChoice j side,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(g.corner_below_mid corner j).trans (attach j side)⟩⟩
  let E := (L.product H).filter fun z => z.1 < z.2
  let addEdge (v : Fin 3 × Fin 2) : E :=
    ⟨(lows v.1,highs (stored v.1 v.2)),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩,
          Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩, attach v.1 v.2⟩⟩
  have inj : Function.Injective addEdge := by
    rintro ⟨a,u⟩ ⟨b,v⟩ matched
    have same := congrArg Subtype.val matched
    have lowerSame : a=b := lows.injective (congrArg Prod.fst same)
    subst b
    have edgeSame : tipChoice a u = tipChoice a v := congrArg Subtype.val
      (highs.injective (congrArg Prod.snd same))
    suffices sideEq : u=v from congrArg (fun side : Fin 2 => (a,side)) sideEq
    fin_cases u <;> fin_cases v
    · rfl
    · exact (distinct a (by simpa [tipChoice] using edgeSame.symm)).elim
    · exact (distinct a (by simpa [tipChoice] using edgeSame)).elim
    · rfl
  have enough : 6 ≤ E.card := by
    simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective addEdge inj
  have lowerContractible := (contractible_upperSet_iff_lowerSet Q).mp contractible
  have small := categorical_incidence_count_lt height (categorical_universe_of_contractible lowerContractible)
    L H (Finset.card_pos.mp (by omega)) disjoint (by simp)
  have considered : E.card < (L∪H).card := small
  rw [Finset.card_union_of_disjoint disjoint,lowerCard,upperCard] at considered
  omega

#print axioms four_peaks_incident_to_weak_corner

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FourMinimumLayout