module

public import FiniteTopologyR865OrdinaryEightOneBeatScannedSource
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepthAssembly

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology ObstructionStructure
open ThirteenNoBeatLayout.OneBeatCore
open WeakTwoThirteenEightTallBoundary

theorem one_ordinary_deletion_excludes_shallow_eight_deep_target (M : MarkedOrder.{0})
    [Finite M.Point] {b : Nat} (size : Nat.card M.Point = 13)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark))
    (one : BeatChainToNoBeat 1 M.Point) : ¬ HasAtlasProfile M 8 1 b 2 := by
  classical
  intro actual
  letI : Fintype M.Point := Fintype.ofFinite M.Point
  have nonbeat : ¬ (UpBeat M.mark ∨ DownBeat M.mark) := by
    intro beat
    obtain ⟨_,_,_,ends⟩ := actual
    obtain ⟨_,before,after⟩ := ends.holds
    have inherited := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp before
    obtain ⟨_,_,firstStable,firstDepth⟩ := inherited
    obtain ⟨_,_,secondStable,secondDepth⟩ := after
    have same : leastStableSubdivisionDepth firstStable = leastStableSubdivisionDepth secondStable := rfl
    exact (by decide : (1 : Nat) ≠ 2) (firstDepth.symm.trans (same.trans secondDepth))
  obtain ⟨point,beat,core⟩ := (show ∃ point : M.Point, (UpBeat point ∨ DownBeat point) ∧
    NoBeat {z : M.Point // z ≠ point} from one)
  obtain ⟨raw,model,listed,shallow,mark,scanned,ord,labels,pin⟩ :=
    actual_one_beat_source_in_scan_any_target M size actual nonbeat irreducible point beat core
  let L := ofRows ord mark.castSucc
  letI : Finite L.Point := inferInstanceAs (Finite (Fin 13))
  have matched : labels.symm M.mark = L.mark := by
    rw [← pin]
    exact labels.symm_apply_apply (show CategoryOrder ord from mark.castSucc)
  have localProfile := HasAtlasProfile.of_orderIso (M := M) (N := L) labels.symm matched actual
  exact no_deep_of_selected_one_beat_scan (known_scanned_core listed shallow) scanned ord localProfile

#print axioms one_ordinary_deletion_excludes_shallow_eight_deep_target

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
