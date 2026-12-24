module

public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumUpperIncidences
public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumCommonOutside
public import FiniteTopologyR865DeepSixOriginalMaximaAboveBound
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FourMinimumLayout

open Topology ObstructionStructure

set_option maxRecDepth 22000
set_option maxHeartbeats 2500000

variable {P : Type*} [PartialOrder P] [Fintype P]

def survivingMin (g : FourMinimumLayout P) {i k : Fin 4} (notMark : k≠i) : g.Extremal i :=
  ⟨⟨g.low k,fun same => notMark (g.low_injective same)⟩,
    fun a eq => g.mid_ne_low a k eq.symm⟩

def survivingPeak (g : FourMinimumLayout P) (i : Fin 4) (a : Fin 6) : g.Extremal i :=
  ⟨⟨g.peak a,g.peak_ne_low a i⟩,g.peak_ne_mid a⟩

theorem survivingMin_distinct (g : FourMinimumLayout P) {i h j : Fin 4}
    {hNot : h≠i} {jNot : j≠i} (different : h≠j) :
    g.survivingMin hNot ≠ g.survivingMin jNot := by
  intro eq
  exact different (g.low_injective (congrArg (fun p : g.Extremal i => p.val.val) eq))

theorem extremal_height_one (g : FourMinimumLayout P) (i : Fin 4) :
    HeightLEOne (g.Extremal i) := by
  intro a b c ab bc
  rcases g.roles b.val.val with ⟨h,hb⟩ | ⟨h,hb⟩ | ⟨h,hb⟩
  · have edge : a.val.val < g.low h := hb ▸ ab
    exact edge.not_ge (g.low_min h edge.le)
  · exact b.property h hb
  · have edge : g.peak h < c.val.val := hb ▸ bc
    exact edge.not_ge (g.peak_max h edge.le)

theorem repeated_middle_four_minima_of_corner (g : FourMinimumLayout P) (clean : NoBeat P)
    (connected : ∀ x y, (comparabilitySetoid P).r x y)
    {i j : Fin 4} (different : i≠j) (cornerI : i=0 ∨ i=1) (cornerJ : j=0 ∨ j=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)))
    (peaks : (maxima P).card = 6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet (g.Deleted i)) b) : 4 ≤ b := by
  classical
  let Q := g.Extremal i
  let minima := (Finset.univ : Finset (Fin 4)).erase i
  let lowLabels : minima ↪ Q :=
    ⟨fun k => g.survivingMin (Finset.ne_of_mem_erase k.property), fun _ _ eq =>
      Subtype.ext (g.low_injective (congrArg (fun p : Q => p.val.val) eq))⟩
  let peakLabels : Fin 6 ↪ Q :=
    ⟨g.survivingPeak i, fun _ _ eq => g.peak_injective (congrArg (fun p : Q => p.val.val) eq)⟩
  let L : Finset Q := Finset.univ.map lowLabels
  let H : Finset Q := Finset.univ.map peakLabels
  have inL (k : Fin 4) (notMark : k≠i) : g.survivingMin notMark ∈ L :=
    Finset.mem_map.mpr ⟨⟨k,Finset.mem_erase.mpr ⟨notMark,Finset.mem_univ _⟩⟩,Finset.mem_univ _,rfl⟩
  have lowCard : L.card=3 := by
    simp [L,minima,Finset.card_erase_of_mem]
  have highCard : H.card=6 := by simp [H]
  have separate : Disjoint L H := Finset.disjoint_left.mpr fun w lo hi => by
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp lo
    obtain ⟨a,_,hit⟩ := Finset.mem_map.mp hi
    exact g.peak_ne_low a x.val (congrArg (fun p : Q => p.val.val) hit)
  have target := g.ordinary_extremal_retract different cornerI cornerJ cover
  have height := g.extremal_height_one i
  have each (p : Q) (pH : p ∈ H) : 2 ≤ (L.filter fun q => q < p).card := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp pH
    obtain ⟨l,r,distinct,lNe,rNe,left,right⟩ :=
      g.two_surviving_minima_below_peak clean connected different cornerI cornerJ contractible peaks before a
    let x : Q := g.survivingMin lNe
    let y : Q := g.survivingMin rNe
    have sub : ({x,y} : Finset Q) ⊆ L.filter (fun q => q < peakLabels a) := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_filter]
      exact ⟨⟨inL l lNe,left⟩,⟨inL r rNe,right⟩⟩
    have card := Finset.card_le_card sub
    rwa [Finset.card_pair (g.survivingMin_distinct distinct)] at card
  by_contra! tooSmall
  have notMarked2 : (2 : Fin 4)≠i := by rcases cornerI with rfl | rfl <;> decide
  have notMarked3 : (3 : Fin 4)≠i := by rcases cornerI with rfl | rfl <;> decide
  have corner2 : j≠2 := by rcases cornerJ with rfl | rfl <;> decide
  have corner3 : j≠3 := by rcases cornerJ with rfl | rfl <;> decide
  let y : Q := g.survivingMin different.symm
  let z : Q := g.survivingMin notMarked2
  let w : Q := g.survivingMin notMarked3
  have noBoth (a : Fin 6) (marked : g.low i < g.peak a) :
      ¬ (g.low 2 ≤ g.peak a ∧ g.low 3 ≤ g.peak a) := by
    intro both
    obtain ⟨k,edge⟩ := g.corner_peak_attaches cornerI contractible marked
    have behind := (g.corner_below_mid cornerJ k).trans edge
    have into : ({y,z,w} : Finset Q) ⊆ L.filter (fun q => q < peakLabels a) := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_filter]
      exact ⟨⟨inL j different.symm,behind⟩,
        ⟨⟨inL 2 notMarked2,(show g.low 2 < g.peak a from lt_of_le_of_ne both.1 (g.peak_ne_low a 2).symm)⟩,
          ⟨inL 3 notMarked3,(show g.low 3 < g.peak a from lt_of_le_of_ne both.2 (g.peak_ne_low a 3).symm)⟩⟩⟩
    have triple : ({y,z,w} : Finset Q).card = 3 := by
      have yz : y≠z := g.survivingMin_distinct corner2
      have yw : y≠w := g.survivingMin_distinct corner3
      have zw : z≠w := g.survivingMin_distinct (by decide : (2 : Fin 4)≠3)
      simp [Finset.card_insert_of_notMem,yz,yw,zw]
    have many := Finset.card_le_card into
    rw [triple] at many
    have dense := dense_of_one_three_and_each_two L H highCard each
      ⟨peakLabels a,Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩,many⟩
    have impossible := dense_three_by_six_has_floor_four height L H lowCard highCard separate dense target
    omega
  obtain ⟨k,outside,shared⟩ :=
    g.all_mark_incident_peaks_share_outside clean cornerI contractible peaks before noBoth
  have other : k≠i := by
    rcases outside with rfl | rfl
    · exact notMarked2
    · exact notMarked3
  have offCorner : j≠k := by
    rcases outside with rfl | rfl
    · exact corner2
    · exact corner3
  let markedPeaks : Finset Q := (g.incidentPeaks i).map peakLabels
  have enough : 4 ≤ markedPeaks.card := by
    rw [Finset.card_map]
    exact g.four_peaks_incident_to_weak_corner clean cornerI contractible
  have bounds (p : Q) (listed : p ∈ markedPeaks) :
      y < p ∧ g.survivingMin other < p := by
    obtain ⟨a,marked,rfl⟩ := Finset.mem_map.mp listed
    have markBelow := (Finset.mem_filter.mp marked).2
    obtain ⟨mid,above⟩ := g.corner_peak_attaches cornerI contractible markBelow
    exact ⟨(g.corner_below_mid cornerJ mid).trans above,
      (show g.low k < g.peak a from lt_of_le_of_ne (shared a markBelow) (g.peak_ne_low a k).symm)⟩
  have limit := common_upper_set_card_le_cover height (g.survivingMin_distinct (i:=i) offCorner)
    markedPeaks bounds target
  omega

theorem repeated_middle_four_minima_target_floor (g : FourMinimumLayout P) (clean : NoBeat P)
    (connected : ∀ x y, (comparabilitySetoid P).r x y)
    (peaks : (maxima P).card = 6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (mark : P) (point : IsWeakPoint mark) {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet {p : P // p≠mark}) b) : 4 ≤ b := by
  rcases g.roles mark with ⟨i,rfl⟩ | ⟨j,rfl⟩ | ⟨a,rfl⟩
  · have corner : i=0 ∨ i=1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (g.outside_minimum_not_weak clean (by decide) (by decide) point).elim
      · exact (g.outside_minimum_not_weak clean (by decide) (by decide) point).elim
    have upper : ContractibleSpace (WithUpperSet (g.UpperOfCorner i)) := by
      rcases point with lower | upper
      · exact (g.lower_contractible_forbids_min i lower).elim
      · exact upper
    rcases corner with rfl | rfl
    · exact g.repeated_middle_four_minima_of_corner clean connected (j:=1)
        (by decide) (Or.inl rfl) (Or.inr rfl) upper peaks before cover
    · exact g.repeated_middle_four_minima_of_corner clean connected (j:=0)
        (by decide) (Or.inr rfl) (Or.inl rfl) upper peaks before cover
  · exact (g.middle_not_weak clean j point).elim
  · have bound : 6 ≤ b + (maximaAbove (g.peak a)).card :=
      ordinary_le_add_maximaAbove_of_deletion (g.peak a) before cover
    have count : (maximaAbove (g.peak a)).card = 1 :=
      maximaAbove_card_of_isMax (show IsMax (g.peak a) from g.peak_max a)
    rw [count] at bound
    omega

#print axioms repeated_middle_four_minima_target_floor

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FourMinimumLayout