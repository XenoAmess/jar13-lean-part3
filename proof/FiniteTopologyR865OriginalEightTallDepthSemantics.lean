module

public import FiniteTopologyR865OriginalEightGreedyCoreDepthMonotonicity
public import FiniteTopologyR865OriginalEightMinimumCoreChecker
public import FiniteTopologyR865OriginalEightDepthRelabelSupport
public import FiniteTopologyModernSharpDropProof
public import FiniteTopologyCategoryDepthSupport
public meta import Batteries.Tactic.OpenPrivate
import all FiniteTopologyCategoryDepthSupport
import all FiniteTopologyPaddedWeakRestoration

@[expose] public section

namespace FiniteTopology.WeakDeletionGreedyPath

open Topology ContinuousMap
open private eraseWholeOrderIso from FiniteTopologyPaddedWeakRestoration

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : Fintype (CategoryOrder order) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : DecidableEq (CategoryOrder order) :=
  inferInstanceAs (DecidableEq (Fin n))

theorem first_cover_of_compressed_beat_core {n : Nat} {r : Rows}
    (ord : StrictOrder n r) (x : CategoryOrder ord)
    (cert : HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision
        (CategoryOrder (compressedOrder ord (live := rowCoreAfterDeletion n r x.val)
          (fun _ hi => rowCoreAfterDeletion_bounded hi))) 1)) 2) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision {y : CategoryOrder ord // y ≠ x} 1)) 2 := by
  let br := (List.range n).erase x.val
  let live := rowCoreAfterDeletion n r x.val
  have bounded : ∀ i ∈ live, i < n := fun _ hi => rowCoreAfterDeletion_bounded hi
  let relabel := compressedIso ord (greedyBeatCore_nodup n (List.nodup_range.erase x.val)) bounded
  have start : alive ord br = Finset.univ.erase x := by
    ext i
    simp only [br, mem_alive, List.nodup_range.mem_erase_iff, List.mem_range,
      i.isLt, and_true, Finset.mem_erase, Finset.mem_univ]
    exact not_congr (show i.val = x.val ↔ i = x from Fin.ext_iff.symm)
  have steps := path ord n br (List.nodup_range.erase _)
    (fun i hi => List.mem_range.mp (List.mem_of_mem_erase hi))
  rw [start] at steps
  obtain ⟨afterHom⟩ := steps.lowerSubdivisionHomotopyEquiv 1
  let survivorHomeo := lowerSetHomeomorph (iteratedSubdivision_congr (eraseWholeOrderIso x).symm 1)
  let active := lowerSetHomeomorph (iteratedSubdivision_congr relabel.symm 1)
  exact cert.of_homotopyEquiv ((survivorHomeo.toHomotopyEquiv.trans afterHom).trans active.toHomotopyEquiv)

#print axioms first_cover_of_compressed_beat_core

end FiniteTopology.WeakDeletionGreedyPath

namespace FiniteTopology.WeakDeletionDepthOutcome

open Topology ContinuousMap WeakDeletionGreedyPath WeakDeletionMaskedBeat

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : Fintype (CategoryOrder order) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : DecidableEq (CategoryOrder order) :=
  inferInstanceAs (DecidableEq (Fin n))

def allMarkedGraphOrCover (n : Nat) (targets : List Rows) (rows : Rows) : Bool :=
  let up := upperMasks n rows
  let down := lowerMasks n rows
  let active := fullMask n
  (List.finRange n).all fun mark =>
    if maskedBeat up down active mark || !maskedWeak up down mark then true
    else
      let core := fastCoreAfterDeletion up down mark
      heightCheck rows core || targets.contains (compressedRows rows core)

theorem depth_le_one_of_checked_graph_or_cover
    {n : Nat} {r : Rows} {targets : List Rows} (ord : StrictOrder n r)
    (checked : allMarkedGraphOrCover n targets r = true)
    (bank : FirstCoverBank targets)
    (x : CategoryOrder ord) (point : IsWeakPoint x) (notBeat : ¬ (UpBeat x ∨ DownBeat x))
    (connected : ∀ v : CategoryOrder ord, (comparabilitySetoid _).r v x)
    {d : Nat} (before : HasStableCategory (CategoryOrder ord) d)
    (after : HasStableCategory {y : CategoryOrder ord // y ≠ x} d)
    (first : leastStableSubdivisionDepth before ≤ 1) (two : d = 2) :
    leastStableSubdivisionDepth after ≤ 1 := by
  let index : Fin n := x
  have mark := List.all_eq_true.mp checked index (List.mem_finRange index)
  have yes : maskedWeak (upperMasks n r) (lowerMasks n r) index = true :=
    (maskedWeak_iff ord x).mpr
      ((greedyWeakCheck_iff ord List.nodup_range (fun _ => List.mem_range.mp) x.val).mpr
        ((weakWithin_iff_isWeakPoint ord x).mpr point))
  have no : maskedBeat (upperMasks n r) (lowerMasks n r) (fullMask n) index = false := by
    rw [maskedBeat_eq r (fullMask n) index,activePoints_fullMask]
    exact Bool.eq_false_iff.mpr (fun beat => notBeat ((beatWithin_full_iff ord x).mp beat))
  have tested : heightCheck r (rowCoreAfterDeletion n r x.val) = true ∨
      compressedRows r (rowCoreAfterDeletion n r x.val) ∈ targets := by
    simpa only [yes,no,Bool.not_true,Bool.false_or,Bool.false_eq_true,if_false,
      fastCoreAfterDeletion_eq r index,Bool.or_eq_true,List.contains_iff_mem] using mark
  rcases tested with graph | listed
  · exact (depthNonRise_of_checked_survivor ord x point connected graph before after).trans first
  · subst d
    let live := rowCoreAfterDeletion n r x.val
    let model := compressedOrder ord (live := live) (fun _ h => rowCoreAfterDeletion_bounded h)
    have cover := first_cover_of_compressed_beat_core ord x
      (bank model (by simp [compressedRows]) listed)
    exact (leastStableSubdivisionDepth_le_iff after 1).mpr ⟨cover, after.2 1⟩

#print axioms depth_le_one_of_checked_graph_or_cover

end FiniteTopology.WeakDeletionDepthOutcome

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open Topology ContinuousMap WeakDeletionDepthOutcome
open private upBeat_iff_orderIso_apply downBeat_iff_orderIso_apply from FiniteTopologyCategoryDepthSupport

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : Fintype (CategoryOrder order) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : DecidableEq (CategoryOrder order) :=
  inferInstanceAs (DecidableEq (Fin n))

theorem depth_le_one_of_labelled_marked_scan
    {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    {n : Nat} {r : Rows} {targets : List Rows} (ord : StrictOrder n r)
    (labels : CategoryOrder ord ≃o P) (checked : allMarkedGraphOrCover n targets r = true)
    (bank : FirstCoverBank targets) (x : P) (point : IsWeakPoint x)
    (nonBeat : ¬ (UpBeat x ∨ DownBeat x))
    (connected : ∀ y, (comparabilitySetoid P).r y x)
    {b j : Nat} (before : OrderCategoryDepthAt P 2 2 8 1)
    (after : OrderCategoryDepthAt {y : P // y ≠ x} 2 2 b j) : j ≤ 1 := by
  let mark := labels.symm x
  have hx : labels mark = x := labels.apply_symm_apply x
  have weakLocal := (isWeakPoint_orderIso_iff labels mark).mpr (hx.symm ▸ point)
  have nonBeatLocal : ¬ (UpBeat mark ∨ DownBeat mark) := fun h =>
    nonBeat (hx ▸ ((upBeat_iff_orderIso_apply labels mark).or
      (downBeat_iff_orderIso_apply labels mark)).mp h)
  have connectedLocal (p : CategoryOrder ord) :
      (comparabilitySetoid (CategoryOrder ord)).r p mark := by
    have route : (comparabilitySetoid (CategoryOrder ord)).r
        (labels.symm (labels p)) (labels.symm x) :=
      Relation.ReflTransGen.lift labels.symm
        (fun _ _ rel => rel.imp (fun le => labels.symm.monotone le)
          (fun le => labels.symm.monotone le)) (labels p) x (connected (labels p))
    simpa only [OrderIso.symm_apply_apply,mark] using route
  let deleted : {y : CategoryOrder ord // y ≠ mark} ≃o {y : P // y ≠ x} :=
    ⟨labels.toEquiv.subtypeEquiv (fun y => not_congr (by
      change (y = mark) ↔ (labels y = x)
      rw [← hx, labels.injective.eq_iff])), labels.map_rel_iff'⟩
  obtain ⟨_,_,sourceStable,sourceDepth⟩ := before.of_orderIso labels
  obtain ⟨_,_,targetStable,targetDepth⟩ := after.of_orderIso deleted
  have bound := depth_le_one_of_checked_graph_or_cover ord checked bank mark weakLocal
    nonBeatLocal connectedLocal sourceStable targetStable sourceDepth.le rfl
  simpa only [targetDepth] using bound

#print axioms depth_le_one_of_labelled_marked_scan

end FiniteTopology.WeakTwoThirteenEightTallBoundary
