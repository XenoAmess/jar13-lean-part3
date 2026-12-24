module

public import FiniteTopologyR865DeepSixSharedCornerFork436PeakStructure
public import FiniteTopologyR865DeepSixThreeBySixCommonNeighbourFloor

public import FiniteTopologyStructure
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Fork436Layout

open Topology ObstructionStructure

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {P : Type*} [PartialOrder P] [Fintype P]

abbrev Deleted (g : Fork436Layout P) (mark : Fin 4) := {p : P // p≠g.low mark}
abbrev Core (g : Fork436Layout P) (mark : Fin 4) :=
  {p : g.Deleted mark // ¬ ∃ m : Fin 3, p.val=g.mid m}

def keptLow (g : Fork436Layout P) {mark k : Fin 4} (different : k≠mark) : g.Core mark :=
  ⟨⟨g.low k,fun eq => different (g.low_inj eq)⟩,fun ⟨j,eq⟩ => g.mid_ne_low j k eq.symm⟩

def keptPeak (g : Fork436Layout P) (mark : Fin 4) (a : Fin 6) : g.Core mark :=
  ⟨⟨g.peak a,g.peak_ne_low a mark⟩,fun ⟨j,eq⟩ => g.peak_ne_mid a j eq⟩

theorem keptLow_ne (g : Fork436Layout P) {mark a b : Fin 4} {aNe : a≠mark} {bNe : b≠mark}
    (different : a≠b) : g.keptLow aNe ≠ g.keptLow bNe :=
  fun eq => different (g.low_inj (congrArg (fun q : g.Core mark => q.val.val) eq))

theorem fold_middle_fork (g : Fork436Layout P) {mark j : Fin 4} (different : mark≠j)
    (markCorner : mark=0 ∨ mark=1) (otherCorner : j=0 ∨ j=1)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet (g.Deleted mark)) b) :
    HasCategoricalOpenCover (WithLowerSet (g.Core mark)) b := by
  classical
  apply cover_of_folding_common_lower_corner (fun p : g.Deleted mark => ∃ m : Fin 3,p.val=g.mid m)
    (g.keptLow different.symm).val (g.keptLow different.symm).property ?_ ?_ cover
  · rintro q ⟨m,eq⟩
    change g.low j ≤ q.val
    exact eq.symm ▸ (g.corners_below_mid otherCorner m).le
  · rintro p q outside ⟨m,qEq⟩ le
    change p.val ≤ g.low j
    have leMid : p.val ≤ g.mid m := qEq ▸ le
    have strict : p.val < g.mid m := lt_of_le_of_ne leMid (fun eq => outside ⟨m,eq⟩)
    rcases g.roles p.val with ⟨l,lowP⟩ | ⟨l,midP⟩ | ⟨a,peakP⟩
    · rw [lowP]
      have two := g.no_other_min_below_middle (lowP ▸ strict)
      rcases markCorner with rfl | rfl <;> rcases otherCorner with rfl | rfl
      · exact (different rfl).elim
      · exact (congrArg g.low (two.resolve_left (fun eq => p.property (lowP.trans (congrArg g.low eq))))).le
      · exact (congrArg g.low (two.resolve_right (fun eq => p.property (lowP.trans (congrArg g.low eq))))).le
      · exact (different rfl).elim
    · exact (outside ⟨l,midP⟩).elim
    · have maximal : IsMax p.val := peakP.symm ▸ g.peak_max a
      exact (strict.not_ge (maximal strict.le)).elim

theorem core_height (g : Fork436Layout P) (mark : Fin 4) : HeightLEOne (g.Core mark) := by
  intro a b c ab bc
  rcases g.roles b.val.val with ⟨l,h⟩ | ⟨j,h⟩ | ⟨k,h⟩
  · have strict : a.val.val < g.low l := h ▸ ab
    exact strict.not_ge (g.low_min l strict.le)
  · exact b.property ⟨j,h⟩
  · have strict : g.peak k < c.val.val := h ▸ bc
    exact strict.not_ge (g.peak_max k strict.le)

theorem fork_middle_floor_of_marked_corner (g : Fork436Layout P) (clean : NoBeat P)
    (connected : ∀ p q, (comparabilitySetoid P).r p q)
    {mark j : Fin 4} (different : mark≠j) (markCorner : mark=0 ∨ mark=1) (otherCorner : j=0 ∨ j=1)
    (contractible : ContractibleSpace (WithUpperSet (g.UpperCorner mark)))
    (peaks : (maxima P).card=6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet (g.Deleted mark)) b) : 4 ≤ b := by
  classical
  let Q := g.Core mark
  let lowCoords := (Finset.univ : Finset (Fin 4)).erase mark
  let Lmap : lowCoords ↪ Q := ⟨fun k => g.keptLow (Finset.ne_of_mem_erase k.property),
    fun _ _ eq => Subtype.ext (g.low_inj (congrArg (fun p : Q => p.val.val) eq))⟩
  let Hmap : Fin 6 ↪ Q := ⟨g.keptPeak mark,
    fun _ _ eq => g.peak_inj (congrArg (fun p : Q => p.val.val) eq)⟩
  let L : Finset Q := Finset.univ.map Lmap
  let H : Finset Q := Finset.univ.map Hmap
  have inL (k : Fin 4) (notMark : k≠mark) : g.keptLow notMark ∈ L :=
    Finset.mem_map.mpr ⟨⟨k,Finset.mem_erase.mpr ⟨notMark,Finset.mem_univ _⟩⟩,Finset.mem_univ _,rfl⟩
  have lowCard : L.card=3 := by simp [L,lowCoords,Finset.card_erase_of_mem]
  have highCard : H.card=6 := by simp [H]
  have separate : Disjoint L H := Finset.disjoint_left.mpr fun p lo hi => by
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp lo
    obtain ⟨y,_,equal⟩ := Finset.mem_map.mp hi
    exact g.peak_ne_low y x.val (congrArg (fun p : Q => p.val.val) equal)
  letI : Nontrivial P := ⟨⟨g.low 0,g.low 1,fun eq => (by decide : (0:Fin 4)≠1) (g.low_inj eq)⟩⟩
  have lowerBounds (a : Fin 6) : ∃ l r : Fin 4, l≠r ∧ l≠mark ∧ r≠mark ∧
      g.low l < g.peak a ∧ g.low r < g.peak a := by
    have notMin : ¬ IsMin (g.peak a) := fun minimum =>
      not_isolated_of_connected (g.low 0) (fun p => connected p _) (g.peak a) ⟨minimum,g.peak_max a⟩
    by_cases marked : g.low mark < g.peak a
    · obtain ⟨m,strict⟩ := g.corner_peak_has_middle markCorner contractible marked
      have chosen := (g.corners_below_mid otherCorner m).trans strict
      rcases g.corner_peak_has_outside_neighbour clean markCorner contractible marked with h | h
      · exact ⟨j,2,by rcases otherCorner with rfl | rfl <;> decide,different.symm,
          by rcases markCorner with rfl | rfl <;> decide,chosen,lt_of_le_of_ne h (g.peak_ne_low a 2).symm⟩
      · exact ⟨j,3,by rcases otherCorner with rfl | rfl <;> decide,different.symm,
          by rcases markCorner with rfl | rfl <;> decide,chosen,lt_of_le_of_ne h (g.peak_ne_low a 3).symm⟩
    · obtain ⟨l,r,diff,lMin,rMin,lLt,rLt⟩ := exists_two_minima_below clean notMin
      have normalize (p : P) (strict : p < g.peak a) (min : IsMin p) :
          ∃ k : Fin 4, k≠mark ∧ p=g.low k := by
        rcases g.roles p with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩
        · exact ⟨k,fun h => marked (h ▸ strict),rfl⟩
        · exact ((g.corners_below_mid markCorner k).not_ge (min (g.corners_below_mid markCorner k).le)).elim
        · exact (strict.not_ge (g.peak_max k strict.le)).elim
      obtain ⟨left,lOutside,rfl⟩ := normalize l lLt lMin
      obtain ⟨right,rOutside,rfl⟩ := normalize r rLt rMin
      exact ⟨left,right,fun h => diff (congrArg g.low h),lOutside,rOutside,lLt,rLt⟩
  have each (p : Q) (listed : p∈H) : 2 ≤ (L.filter fun q => q<p).card := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp listed
    obtain ⟨l,r,diff,lNe,rNe,one,two⟩ := lowerBounds a
    have sub : ({g.keptLow lNe,g.keptLow rNe} : Finset Q) ⊆ L.filter (fun q => q<Hmap a) := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_filter]
      exact ⟨⟨inL l lNe,one⟩,⟨inL r rNe,two⟩⟩
    have count := Finset.card_le_card sub
    rwa [Finset.card_pair (g.keptLow_ne diff)] at count
  apply three_by_six_floor_of_common_neighbours (g.core_height mark) L H lowCard highCard separate each ?_
    (g.fold_middle_fork different markCorner otherCorner cover)
  intro sparse
  obtain ⟨a,b',aNe,aTop,bTop⟩ := g.two_peaks_above_top_middle clean
  obtain ⟨c,cLeft,cNoTop⟩ := g.exists_peak_above_only_lower_mid clean (Or.inl rfl)
  obtain ⟨d,dRight,dNoTop⟩ := g.exists_peak_above_only_lower_mid clean (Or.inr rfl)
  have cNeD : c≠d := by
    intro same
    exact cNoTop (g.peak_above_both_fork_feet_has_top_middle markCorner contractible c cLeft (same.symm ▸ dRight))
  have aNeC : a≠c := fun eq => cNoTop (eq ▸ aTop.le)
  have bNeC : b'≠c := fun eq => cNoTop (eq ▸ bTop.le)
  have aNeD : a≠d := fun eq => dNoTop (eq ▸ aTop.le)
  have bNeD : b'≠d := fun eq => dNoTop (eq ▸ bTop.le)
  let commonInputs : Finset (Fin 6) := {a,b',c,d}
  have cFour : commonInputs.card=4 := by
    simp [commonInputs,Finset.card_insert_of_notMem,aNe,aNeC,aNeD,bNeC,bNeD,cNeD]
  have marked (p : Fin 6) (pMem : p ∈ commonInputs) : g.low mark < g.peak p := by
    simp only [commonInputs,Finset.mem_insert,Finset.mem_singleton] at pMem
    rcases pMem with rfl | rfl | rfl | rfl
    · exact (g.corners_below_mid markCorner 2).trans aTop
    · exact (g.corners_below_mid markCorner 2).trans bTop
    · exact (g.corners_below_mid markCorner 0).trans cLeft
    · exact (g.corners_below_mid markCorner 1).trans dRight
  have p0 : g.low mark < g.peak a := (g.corners_below_mid markCorner 2).trans aTop
  have not2 : (2 : Fin 4)≠mark := by rcases markCorner with rfl | rfl <;> decide
  have not3 : (3 : Fin 4)≠mark := by rcases markCorner with rfl | rfl <;> decide
  have ne2 : j≠2 := by rcases otherCorner with rfl | rfl <;> decide
  have ne3 : j≠3 := by rcases otherCorner with rfl | rfl <;> decide
  have bothImpossible : ¬ (g.low 2 ≤ g.peak a ∧ g.low 3 ≤ g.peak a) := by
    intro both
    let y : Q := g.keptLow different.symm
    let z : Q := g.keptLow not2
    let w : Q := g.keptLow not3
    have triple : ({y,z,w} : Finset Q).card=3 := by
      have yz : y≠z := g.keptLow_ne ne2
      have yw : y≠w := g.keptLow_ne ne3
      have zw : z≠w := g.keptLow_ne (by decide : (2:Fin 4)≠3)
      simp [Finset.card_insert_of_notMem,yz,yw,zw]
    have sub : ({y,z,w} : Finset Q) ⊆ L.filter (fun q => q<Hmap a) := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_filter]
      exact ⟨⟨inL j different.symm,(g.corners_below_mid otherCorner 2).trans aTop⟩,
         ⟨⟨inL 2 not2,(show g.low 2 < g.peak a from lt_of_le_of_ne both.1 (g.peak_ne_low a 2).symm)⟩,
          ⟨inL 3 not3,(show g.low 3 < g.peak a from lt_of_le_of_ne both.2 (g.peak_ne_low a 3).symm)⟩⟩⟩
    have count := Finset.card_le_card sub
    rw [triple] at count
    have bound := sparse (Hmap a) (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)
    have fixedBound : (L.filter fun q => q < Hmap a).card ≤ 2 := by
      convert bound using 1 <;> first
        | rfl
        | exact Subsingleton.elim _ _
        | ext q <;> simp only [Finset.mem_filter]
    exact (by decide : ¬3≤2) (count.trans fixedBound)
  have sameOutside (l : Fin 4) (out : l=2 ∨ l=3) (atA : g.low l ≤ g.peak a)
      (p : Fin 6) (there : p∈commonInputs) : g.low l ≤ g.peak p := by
    by_cases equal : p=a
    · simpa only [equal] using atA
    · have share := g.shared_top_middle_peak_has_common_outside markCorner contractible peaks before
        aTop (marked p there) (fun eq => equal eq.symm)
      rcases out with rfl | rfl
      · exact (share.resolve_right fun right => bothImpossible ⟨atA,right.1⟩).2
      · exact (share.resolve_left fun left => bothImpossible ⟨left.1,atA⟩).2
  have outside := g.corner_peak_has_outside_neighbour clean markCorner contractible p0
  have finish (l : Fin 4) (unmarked : l≠mark) (dist : j≠l)
      (shared : ∀ p∈commonInputs,g.low l ≤ g.peak p) :
      ∃ x y : Q, x≠y ∧ ∃ common : Finset Q, 4≤common.card ∧ ∀ p∈common,x<p ∧ y<p := by
    refine ⟨g.keptLow different.symm,g.keptLow unmarked,g.keptLow_ne dist,commonInputs.map Hmap,
      by rw [Finset.card_map,cFour],?_⟩
    intro p hp
    obtain ⟨a,there,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨m,edge⟩ := g.corner_peak_has_middle markCorner contractible (marked a there)
    exact ⟨(g.corners_below_mid otherCorner m).trans edge,
      (show g.low l < g.peak a from lt_of_le_of_ne (shared a there) (g.peak_ne_low a l).symm)⟩
  rcases outside with h | h
  · exact finish 2 not2 ne2 (sameOutside 2 (Or.inl rfl) h)
  · exact finish 3 not3 ne3 (sameOutside 3 (Or.inr rfl) h)

theorem fork436_target_floor (g : Fork436Layout P) (clean : NoBeat P)
    (connected : ∀ p q, (comparabilitySetoid P).r p q)
    (peaks : (maxima P).card=6) (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (mark : P) (point : IsWeakPoint mark) {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet {p : P // p≠mark}) b) : 4≤b := by
  rcases g.roles mark with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨a,rfl⟩
  · have corner : i=0 ∨ i=1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (g.no_weak_outside_minimum clean (by decide) (by decide) point).elim
      · exact (g.no_weak_outside_minimum clean (by decide) (by decide) point).elim
    have upper : ContractibleSpace (WithUpperSet (g.UpperCorner i)) := by
      rcases point with lower | upper
      · exact (g.no_lower_contractible_at_low i lower).elim
      · exact upper
    rcases corner with rfl | rfl
    · exact g.fork_middle_floor_of_marked_corner clean connected (j:=1)
        (by decide) (Or.inl rfl) (Or.inr rfl) upper peaks before cover
    · exact g.fork_middle_floor_of_marked_corner clean connected (j:=0)
        (by decide) (Or.inr rfl) (Or.inl rfl) upper peaks before cover
  · fin_cases i
    · exact (g.no_weak_lower_middle clean (Or.inl rfl) point).elim
    · exact (g.no_weak_lower_middle clean (Or.inr rfl) point).elim
    · exact (g.no_weak_top_middle clean point).elim
  · have bound : 6 ≤ b + (maximaAbove (g.peak a)).card :=
      ordinary_le_add_maximaAbove_of_deletion (g.peak a) before cover
    have count : (maximaAbove (g.peak a)).card=1 :=
      maximaAbove_card_of_isMax (show IsMax (g.peak a) from g.peak_max a)
    rw [count] at bound
    omega

#print axioms fork_middle_floor_of_marked_corner
#print axioms fork436_target_floor

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Fork436Layout