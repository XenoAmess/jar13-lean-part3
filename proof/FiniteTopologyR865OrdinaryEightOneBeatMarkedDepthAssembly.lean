module

public import ThirteenOneBeatExactCatalogue
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth00
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth01
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth02
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth03
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth04
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth05
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth06
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth07
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth08
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth09
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth10
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth11
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth12
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth13
public import FiniteTopologyR865OrdinaryEightOneBeatMarkedDepth14

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open Topology WeakDeletionDepthOutcome WeakTwoThirteenEightDepthBanks
open ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 70000

theorem no_deep_of_selected_one_beat_scan {r raw : Rows} {mark : Fin 12}
    (known : r ∈ checkedCores) (scanned : raw ∈ scannedMarkedRows r mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  simp only [checkedCores,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SelectedDepthC00.no_deep_of_old_route scanned ord
  · exact SelectedDepthC01.no_deep_of_old_route scanned ord
  · exact SelectedDepthC02.no_deep_of_old_route scanned ord
  · exact SelectedDepthC03.no_deep_of_old_route scanned ord
  · exact SelectedDepthC04.no_deep_of_old_route scanned ord
  · exact SelectedDepthC05.no_deep_of_old_route scanned ord
  · exact SelectedDepthC06.no_deep_of_old_route scanned ord
  · exact SelectedDepthC07.no_deep_of_old_route scanned ord
  · exact SelectedDepthC08.no_deep_of_old_route scanned ord
  · exact SelectedDepthC09.no_deep_of_old_route scanned ord
  · exact SelectedDepthC10.no_deep_of_old_route scanned ord
  · exact SelectedDepthC11.no_deep_of_old_route scanned ord
  · exact SelectedDepthC12.no_deep_of_old_route scanned ord
  · exact SelectedDepthC13.no_deep_of_old_route scanned ord
  · exact SelectedDepthC14.no_deep_of_old_route scanned ord
  · exact SelectedDepthC15.no_deep_of_old_route scanned ord
  · exact SelectedDepthC17.no_deep_of_old_route scanned ord
  · exact SelectedDepthC18.no_deep_of_old_route scanned ord
  · exact SelectedDepthC19.no_deep_of_old_route scanned ord
  · exact SelectedDepthC20.no_deep_of_old_route scanned ord
  · exact SelectedDepthC21.no_deep_of_old_route scanned ord
  · exact SelectedDepthC22.no_deep_of_old_route scanned ord
  · exact SelectedDepthC23.no_deep_of_old_route scanned ord
  · exact SelectedDepthC24.no_deep_of_old_route scanned ord
  · exact SelectedDepthC25.no_deep_of_old_route scanned ord
  · exact SelectedDepthC26.no_deep_of_old_route scanned ord
  · exact SelectedDepthC27.no_deep_of_old_route scanned ord
  · exact SelectedDepthC28.no_deep_of_old_route scanned ord
  · exact SelectedDepthC29.no_deep_of_old_route scanned ord
  · exact SelectedDepthC30.no_deep_of_old_route scanned ord
  · exact SelectedDepthC31.no_deep_of_old_route scanned ord
  · exact SelectedDepthC33.no_deep_of_old_route scanned ord
  · exact SelectedDepthC34.no_deep_of_old_route scanned ord
  · exact SelectedDepthC35.no_deep_of_old_route scanned ord
  · exact SelectedDepthC36.no_deep_of_old_route scanned ord
  · exact SelectedDepthC39.no_deep_of_old_route scanned ord
  · exact SelectedDepthC40.no_deep_of_old_route scanned ord
  · exact SelectedDepthC41.no_deep_of_old_route scanned ord
  · exact SelectedDepthC42.no_deep_of_old_route scanned ord
  · exact SelectedDepthC43.no_deep_of_old_route scanned ord
  · exact SelectedDepthC44.no_deep_of_old_route scanned ord
  · exact SelectedDepthC45.no_deep_of_old_route scanned ord
  · exact SelectedDepthC46.no_deep_of_old_route scanned ord
  · exact SelectedDepthC47.no_deep_of_old_route scanned ord
  · exact SelectedDepthC48.no_deep_of_old_route scanned ord

#print axioms no_deep_of_selected_one_beat_scan

end FiniteTopology.WeakTwoThirteenEightTallBoundary
