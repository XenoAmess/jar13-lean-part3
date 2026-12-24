module

public import FiniteTopologyR865OriginalEightTallDepthSemantics
public import FiniteTopologyR865OriginalEightTallBoundaryTarget1Bank
public import ThirteenOneBeatRouteWitness
public import FiniteTopologyMarkedAtlasPredecessor

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open Topology WeakDeletionDepthOutcome WeakDeletionGreedyPath WeakDeletionMaskedBeat
open WeakTwoThirteenEightDepthBanks

def markedGraphOrCover (n : Nat) (targets : List Rows) (row : Rows) (mark : Fin n) : Bool :=
  let live := fastCoreAfterDeletion (upperMasks n row) (lowerMasks n row) mark
  heightCheck row live || targets.contains (compressedRows row live)

theorem depth_le_one_of_selected_graph_or_cover {n : Nat} {r : Rows}
    {targets : List Rows} (ord : StrictOrder n r) (mark : Fin n)
    (checked : markedGraphOrCover n targets r mark = true) (bank : FirstCoverBank targets)
    (weak : IsWeakPoint (show CategoryOrder ord from mark))
    (connected : ∀ z : CategoryOrder ord, (comparabilitySetoid _).r z mark)
    (before : HasStableCategory (CategoryOrder ord) 2)
    (after : HasStableCategory {z : CategoryOrder ord // z ≠ mark} 2)
    (atMostOne : leastStableSubdivisionDepth before ≤ 1) :
    leastStableSubdivisionDepth after ≤ 1 := by
  have tested : heightCheck r (rowCoreAfterDeletion n r mark.val) = true ∨
      compressedRows r (rowCoreAfterDeletion n r mark.val) ∈ targets := by
    simpa only [markedGraphOrCover,fastCoreAfterDeletion_eq r mark,Bool.or_eq_true,List.contains_iff_mem] using checked
  rcases tested with graph | listed
  · exact (depthNonRise_of_checked_survivor ord mark weak connected graph before after).trans atMostOne
  · let live := rowCoreAfterDeletion n r mark.val
    let model := compressedOrder ord (live := live) (fun _ h => rowCoreAfterDeletion_bounded h)
    have cover := first_cover_of_compressed_beat_core ord mark
      (bank model (by simp [compressedRows]) listed)
    exact (leastStableSubdivisionDepth_le_iff after 1).mpr ⟨cover,after.2 1⟩

def selectedOneBeatRoute (entry : ThirteenNoBeatLayout.OneBeatCore.RouteWitness) : Bool :=
  markedGraphOrCover 13 (keys targetRelabel1) entry.raw entry.mark.castSucc

theorem no_deep_endpoint_of_selected_one_beat_row {r : Rows} (ord : StrictOrder 13 r)
    (mark : Fin 12) (checked : markedGraphOrCover 13 (keys targetRelabel1) r mark.castSucc = true) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  intro actual
  classical
  letI : Fintype (CategoryOrder ord) := inferInstanceAs (Fintype (Fin 13))
  letI : DecidableEq (CategoryOrder ord) := inferInstanceAs (DecidableEq (Fin 13))
  let point : CategoryOrder ord := mark.castSucc
  have conn : orderComponentCount (CategoryOrder ord) = 1 := actual.2.2.1
  have connected := (orderComponentCount_eq_one_iff_connected point).mp conn
  have endpoints := MarkedOrder.WeakDeletionProfiles.holds
    (M := MarkedOrder.ofRows ord mark.castSucc)
    (finite := show Fintype (MarkedOrder.ofRows ord mark.castSucc).Point from inferInstanceAs (Fintype (Fin 13)))
    (equal := show DecidableEq (MarkedOrder.ofRows ord mark.castSucc).Point from inferInstanceAs (DecidableEq (Fin 13)))
    actual.2.2.2
  obtain ⟨weak,before,after⟩ := endpoints
  obtain ⟨_,_,stableBefore,depthBefore⟩ := before
  obtain ⟨_,_,stableAfter,depthAfter⟩ := after
  have enough := depth_le_one_of_selected_graph_or_cover ord mark.castSucc checked target_bank_1
    weak connected stableBefore stableAfter depthBefore.le
  have twice : 2 ≤ leastStableSubdivisionDepth stableAfter := le_of_eq depthAfter.symm
  exact (by decide : ¬ (2 : Nat) ≤ 1) (twice.trans enough)

#print axioms depth_le_one_of_selected_graph_or_cover
#print axioms no_deep_endpoint_of_selected_one_beat_row

end FiniteTopology.WeakTwoThirteenEightTallBoundary