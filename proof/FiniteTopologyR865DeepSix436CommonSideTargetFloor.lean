module

public import FiniteTopologyR865DeepSix436CommonSideEnoughIncidentPeaks
public import FiniteTopologyR865DeepSixThreeBySixCommonNeighbourFloor

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436

open Topology ObstructionStructure
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {P : Type*} [PartialOrder P] [Fintype P]

abbrev CommonDeleted (g : SharedPair436 P) := {q : P // q≠g.low 0}
abbrev CommonFolded (g : SharedPair436 P) := {q : g.CommonDeleted // ¬ ∃ i, q.val=g.allMiddle i}

def commonKeptLow (g : SharedPair436 P) {j : Fin 4} (kept : j≠0) : g.CommonFolded :=
  ⟨⟨g.low j,fun eq => kept (g.low_inj eq)⟩,fun ⟨i,eq⟩ => g.all_middle_ne_low i j eq.symm⟩

def commonKeptPeak (g : SharedPair436 P) (j : Fin 6) : g.CommonFolded :=
  ⟨⟨g.peak j,g.peak_ne_low j 0⟩,fun ⟨i,eq⟩ => g.peak_ne_all_middle j i eq⟩

theorem fold_common_deleted_all_middle (g : SharedPair436 P) {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet g.CommonDeleted) b) :
    HasCategoricalOpenCover (WithLowerSet g.CommonFolded) b := by
  classical
  let middle (q : g.CommonDeleted) := ∃ i, q.val=g.allMiddle i
  let toCorner (q : g.CommonDeleted) (h : middle q) := g.commonKeptLow (other_low_nonzero (Classical.choose h))
  have compare {p q : g.CommonDeleted} (hp : middle p) (hq : middle q) (le : p≤q) : p=q := by
    obtain ⟨i,eqP⟩ := hp
    obtain ⟨j,eqQ⟩ := hq
    rcases lt_or_eq_of_le le with strict | equal
    · have rel : g.allMiddle i < g.allMiddle j := eqP ▸ (eqQ ▸ strict)
      exact (((g.low_below_middle_iff j _).mp rel).elim (g.all_middle_ne_low i 0)
        (g.all_middle_ne_low i (otherLow j))).elim
    · exact equal
  apply cover_of_folding_middle_antichain middle toCorner compare ?_ ?_ cover
  · intro q h
    change g.low (otherLow (Classical.choose h)) ≤ q.val
    have lower : g.low (otherLow (Classical.choose h)) ≤ g.allMiddle (Classical.choose h) :=
      ((g.low_below_middle_iff _ _).mpr (Or.inr rfl)).le
    exact lower.trans (Classical.choose_spec h).ge
  · intro p q hp hq ordered
    change p.val ≤ g.low (otherLow (Classical.choose hq))
    have le : p.val ≤ g.allMiddle (Classical.choose hq) := Classical.choose_spec hq ▸ ordered
    have strict := lt_of_le_of_ne le (fun eq => hp ⟨_,eq⟩)
    exact (((g.low_below_middle_iff _ _).mp strict).resolve_left p.property).le

theorem folded_common_height (g : SharedPair436 P) : HeightLEOne g.CommonFolded := by
  intro a b c ab bc
  rcases g.common_roles b.val.val with ⟨i,eq⟩ | ⟨i,eq⟩ | ⟨j,eq⟩
  · have strict : a.val.val < g.low i := eq ▸ ab
    exact strict.not_ge (g.minimum i strict.le)
  · exact b.property ⟨i,eq⟩
  · have strict : g.peak j < c.val.val := eq ▸ bc
    exact strict.not_ge (g.maximum j strict.le)

/-- At the common side of the shared pair of supports, all three intermediate
points fold to their other minima. Either the folded order is incidence dense,
or four peaks have the same pair of retained neighbours. -/
theorem floor_of_common_minimum (g : SharedPair436 P) (clean : NoBeat P)
    (connected : ∀ p q, (comparabilitySetoid P).r p q)
    (link : ContractibleSpace (WithUpperSet g.CommonLink)) (peaks : (maxima P).card=6)
    (before : HasOrdinaryCategory (WithLowerSet P) 6)
    {b : Nat} (cover : HasCategoricalOpenCover (WithLowerSet g.CommonDeleted) b) : 4≤b := by
  classical
  let Q := g.CommonFolded
  let coord := (Finset.univ : Finset (Fin 4)).erase 0
  let lower : coord ↪ Q := ⟨fun l => g.commonKeptLow (Finset.ne_of_mem_erase l.property),
    fun _ _ eq => Subtype.ext (g.low_inj (congrArg (fun x : Q => x.val.val) eq))⟩
  let upper : Fin 6 ↪ Q := ⟨g.commonKeptPeak,fun _ _ eq => g.peak_inj (congrArg (fun x : Q => x.val.val) eq)⟩
  let L := Finset.univ.map lower
  let H := Finset.univ.map upper
  have three : L.card=3 := by simp [L,coord]
  have six : H.card=6 := by simp [H]
  have apart : Disjoint L H := by
    apply Finset.disjoint_left.mpr
    intro q lo hi
    obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp lo
    obtain ⟨a,_,eq⟩ := Finset.mem_map.mp hi
    exact g.peak_ne_low a l.val (congrArg (fun x : Q => x.val.val) eq)
  have inL {l : Fin 4} (ne : l≠0) : g.commonKeptLow ne ∈ L :=
    Finset.mem_map.mpr ⟨⟨l,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩⟩,Finset.mem_univ _,rfl⟩
  have separated {l r : Fin 4} {lNe : l≠0} {rNe : r≠0} (ne : l≠r) :
      g.commonKeptLow lNe ≠ g.commonKeptLow rNe :=
    fun eq => ne (g.low_inj (congrArg (fun x : Q => x.val.val) eq))
  have each (q : Q) (found : q∈H) : 2 ≤ (L.filter fun x => x<q).card := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp found
    obtain ⟨l,r,ne,lNe,rNe,la,ra⟩ := g.two_surviving_neighbours clean connected link peaks before a
    have contained : ({g.commonKeptLow lNe,g.commonKeptLow rNe} : Finset Q) ⊆
        L.filter (fun x => x<upper a) := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_filter]
      exact ⟨⟨inL lNe,la⟩,inL rNe,ra⟩
    simpa only [Finset.card_pair (separated ne)] using Finset.card_le_card contained
  apply three_by_six_floor_of_common_neighbours g.folded_common_height L H three six apart each ?_
    (g.fold_common_deleted_all_middle cover)
  intro sparse
  have sparseKey (a : Fin 6) : (g.retainedNeighbours a).card≤2 := by
    let into (l : g.retainedNeighbours a) : L.filter (fun x => x<upper a) := by
      have cond := (Finset.mem_filter.mp l.property).2
      exact ⟨g.commonKeptLow cond.1,Finset.mem_filter.mpr ⟨inL cond.1,cond.2⟩⟩
    have inj : Function.Injective into := fun _ _ eq => Subtype.ext
      (g.low_inj (congrArg (fun q => q.val.val.val) eq))
    have count := Fintype.card_le_of_injective into inj
    simp only [Fintype.card_coe] at count
    exact count.trans (sparse (upper a) (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩))
  let indices := g.commonIncidentPeaks
  have enough := g.four_incident_peaks_at_common_side clean link peaks
  obtain ⟨a,listed⟩ := Finset.card_pos.mp (show 0 < indices.card from
    lt_of_lt_of_le (by decide : 0 < 4) enough)
  obtain ⟨l,r,ne,lNe,rNe,la,ra⟩ := g.two_surviving_neighbours clean connected link peaks before a
  let common := indices.map upper
  refine ⟨g.commonKeptLow lNe,g.commonKeptLow rNe,separated ne,common,?_,?_⟩
  · simpa [common,indices] using enough
  · intro q found
    obtain ⟨j,inIndices,rfl⟩ := Finset.mem_map.mp found
    have aLink := (Finset.mem_filter.mp listed).2
    have jLink := (Finset.mem_filter.mp inIndices).2
    have same := g.linked_peaks_equal_neighbours_when_sparse clean link peaks before sparseKey aLink jLink
    have lIn : l∈g.retainedNeighbours a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lNe,la⟩
    have rIn : r∈g.retainedNeighbours a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rNe,ra⟩
    rw [same] at lIn rIn
    exact ⟨(Finset.mem_filter.mp lIn).2.2,(Finset.mem_filter.mp rIn).2.2⟩

#print axioms fold_common_deleted_all_middle
#print axioms floor_of_common_minimum

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436
