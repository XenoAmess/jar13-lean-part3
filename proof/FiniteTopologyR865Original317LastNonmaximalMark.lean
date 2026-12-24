module

public import FiniteTopologyR865Original317ExcludeOldMaximalMark
public import FiniteTopologyR865OriginalOneBeat732ForcedAnchor
public import FiniteTopologyLSWeakDeletionEncodedDoubleDominator

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology ObstructionStructure

local instance {n : Nat} {r : Rows} (h : StrictOrder n r) : Fintype (CategoryOrder h) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (h : StrictOrder n r) : DecidableEq (CategoryOrder h) :=
  inferInstanceAs (DecidableEq (Fin n))

private theorem maxima_card_le_of_deleted_point
    {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] (x : P) :
    (maxima P).card ≤ (maxima {y : P // y ≠ x}).card + 1 := by
  classical
  let Q := {y : P // y ≠ x}
  change (maxima P).card ≤ (maxima Q).card + 1
  let membership := (maxima Q).map (⟨Subtype.val, Subtype.val_injective⟩ : Q ↪ P)
  have retained : (maxima P).erase x ⊆ membership := by
    intro y h
    obtain ⟨other, max⟩ := Finset.mem_erase.mp h
    apply Finset.mem_map.mpr
    refine ⟨⟨y, other⟩, mem_maxima.mpr ?_, rfl⟩
    apply isMax_iff_forall_not_lt.mpr
    intro z
    exact (mem_maxima.mp max).not_lt
  have smaller := Finset.card_le_card retained
  rw [show membership.card = (maxima Q).card from Finset.card_map _] at smaller
  by_cases max : x ∈ maxima P
  · have equality := Finset.card_erase_add_one max
    omega
  · rw [Finset.erase_eq_self.mpr max] at smaller
    omega

private theorem middle_eq_of_orderIso {A B : Type} [PartialOrder A] [PartialOrder B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (e : A ≃o B) :
    (middle A).card = (middle B).card := by
  have carried (x : A) : x ∈ middle A ↔ e x ∈ middle B := by
    rw [mem_middle,mem_middle]
    exact and_congr (not_congr (OrderIso.isMin_apply e).symm)
      (not_congr (OrderIso.isMax_apply e).symm)
  simpa only [Fintype.card_coe] using Fintype.card_congr (e.toEquiv.subtypeEquiv carried)

private theorem maxima_eq_of_orderIso {A B : Type} [PartialOrder A] [PartialOrder B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (e : A ≃o B) :
    (maxima A).card = (maxima B).card := by
  have carried (x : A) : x ∈ maxima A ↔ e x ∈ maxima B := by
    rw [mem_maxima,mem_maxima]
    exact (OrderIso.isMax_apply e).symm
  simpa only [Fintype.card_coe] using Fintype.card_congr (e.toEquiv.subtypeEquiv carried)

/-- With an eleven-point weak-free core of profile 317, an actual
ordinary-seven to ordinary-two deletion must mark the last dominator,
and the mark cannot be maximal in the original core. -/
theorem only_last_nonmaximal_dominator_in_original317
    {r : Rows} {d e : DownUpDescriptor} (seed : StrictOrder 11 r)
    (mid : StrictOrder 12 (appendDownUp 11 r d))
    (full : StrictOrder 13 (appendDownUp 12 (appendDownUp 11 r d) e))
    (p : Fin 11) (q : Fin 12)
    (first : d.IsBeatInsertionWith r p) (last : e.IsBeatInsertionWith (appendDownUp 11 r d) q)
    (few : (middle (CategoryOrder seed)).card = 1)
    (peaks : (maxima (CategoryOrder seed)).card = 7)
    (noWeak : NoWeakPoint (CategoryOrder seed))
    (x : Fin 11) (weak : IsWeakPoint (show CategoryOrder full from x.castSucc.castSucc))
    (before : HasOrdinaryCategory (WithLowerSet (CategoryOrder full)) 7)
    (after : HasCategoricalOpenCover (WithLowerSet {y : CategoryOrder full //
      y ≠ x.castSucc.castSucc}) 2) :
    x.castSucc = q ∧ ¬ IsMax (show CategoryOrder seed from x) := by
  classical
  let u : CategoryOrder full := (Fin.last 11).castSucc
  let v : CategoryOrder full := Fin.last 12
  let mark : CategoryOrder full := x.castSucc.castSucc
  let forward := appendDownUpDeleteLastOrderIso seed mid
  let up := appendDownUpDeleteLastOrderIso mid full
  have firstDom : BeatDominatedBy (P := CategoryOrder mid) (Fin.last 11) p.castSucc :=
    (appendDownUp_beatWitness_iff mid p).mpr first
  have secondDom : BeatDominatedBy (P := CategoryOrder full) v q.castSucc :=
    (appendDownUp_beatWitness_iff full q).mpr last
  have firstMiddle := middle_card_le_succ_of_beat_attachment firstDom
  rw [← middle_eq_of_orderIso forward] at firstMiddle
  have firstMax := maxima_card_le_of_deleted_point (P := CategoryOrder mid) (Fin.last 11)
  rw [← maxima_eq_of_orderIso forward] at firstMax
  have awayFromLast : mark ≠ v := Fin.castSucc_ne_last _
  have awayFromFirst : mark ≠ u := fun h =>
    Fin.castSucc_ne_last x (Fin.castSucc_injective 12 h)
  have bounds : letI : Fintype {y : CategoryOrder full // y ≠ v} := Fintype.ofFinite _
      (middle {y : CategoryOrder full // y ≠ v}).card ≤ 2 ∧
        (maxima {y : CategoryOrder full // y ≠ v}).card ≤ 8 := by
    letI : Fintype {y : CategoryOrder full // y ≠ v} := Fintype.ofFinite _
    rw [← middle_eq_of_orderIso up, ← maxima_eq_of_orderIso up]
    exact ⟨by omega,by omega⟩
  have same := mark_eq_dominator_of_one_beat_core_with_two_middles
    secondDom awayFromLast bounds weak before after
  refine ⟨(Fin.castSucc_injective 12 same).symm,?_⟩
  have noBeat : ¬ (UpBeat mark ∨ DownBeat mark) := by
    intro markedBeat
    obtain ⟨hom⟩ := beatDeletion_lowerSubdivision_homotopyEquiv markedBeat 0
    exact before.2 2 (by decide) (after.of_homotopyEquiv hom)
  let restricted : {y : CategoryOrder mid // y ≠ Fin.last 11} ≃o
      {y : {z : CategoryOrder full // z ≠ v} // y.val ≠ u} :=
    ⟨up.toEquiv.subtypeEquiv (fun y => by
      change y ≠ Fin.last 11 ↔ y.castSucc ≠ (Fin.last 11).castSucc
      exact not_congr (Fin.castSucc_injective 12).eq_iff.symm), up.map_rel_iff'⟩
  let flatten : {y : {z : CategoryOrder full // z ≠ v} // y.val ≠ u} ≃o
      {y : CategoryOrder full // y ≠ u ∧ y ≠ v} :=
    ⟨⟨fun y => ⟨y.val.val,y.property,y.val.property⟩,
      fun y => ⟨⟨y.val,y.property.2⟩,y.property.1⟩,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  let old := (forward.trans restricted).trans flatten
  have clean : NoWeakPoint {y : CategoryOrder full // y ≠ u ∧ y ≠ v} := by
    intro y localWeak
    exact noWeak (old.symm y) ((isWeakPoint_orderIso_iff old.symm y).mp localWeak)
  have nonmax := not_maximal_mark_in_two_insertions_of_noWeak_core
    awayFromFirst awayFromLast clean weak noBeat before after
  exact fun maximal => nonmax (by
    change IsMax (old (show CategoryOrder seed from x))
    exact (OrderIso.isMax_apply old).mpr maximal)

#print axioms only_last_nonmaximal_dominator_in_original317

end FiniteTopology.WeakTwoThirteenSevenTwoModern
