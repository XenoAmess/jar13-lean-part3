module

public import FiniteTopologyModernFirstBeatCoverEntry
public import FiniteTopologyDeepEightBeatFreeNormalForm

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenFiveTwo.BeatFreeTargets

open Topology

set_option maxHeartbeats 0
set_option maxRecDepth 95000
set_option linter.style.haveILetI false

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    Fintype (CategoryOrder ord) := inferInstanceAs (Fintype (Fin n))
local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    DecidableEq (CategoryOrder ord) := inferInstanceAs (DecidableEq (Fin n))


namespace Target2469

def rows : Rows := [3960, 4008, 4048, 3072, 3584, 0, 0, 0, 0, 0, 0, 0]
private def first : FirstBeatCoverEntry := ⟨rows,⟨[258, 532, 2068, 130, 2065, 33, 260, 529, 65], [⟨9, 10, true⟩, ⟨10, 0, false⟩, ⟨12, 13, true⟩, ⟨13, 0, false⟩, ⟨15, 16, true⟩, ⟨16, 1, false⟩, ⟨1, 20, true⟩, ⟨20, 18, false⟩, ⟨18, 21, true⟩, ⟨21, 2, false⟩, ⟨23, 27, true⟩, ⟨25, 28, true⟩, ⟨22, 26, true⟩, ⟨26, 6, false⟩, ⟨27, 7, false⟩, ⟨7, 47, true⟩, ⟨0, 40, true⟩, ⟨28, 8, false⟩, ⟨8, 48, true⟩, ⟨2, 42, true⟩, ⟨6, 46, true⟩, ⟨40, 47, true⟩, ⟨42, 48, true⟩, ⟨39, 46, true⟩, ⟨47, 46, false⟩, ⟨46, 48, true⟩]⟩, ⟨[257, 2058, 1033, 2057, 1041, 1044, 132, 68, 514, 34, 1034], [⟨7, 37, true⟩, ⟨8, 38, true⟩, ⟨6, 36, true⟩, ⟨9, 11, true⟩, ⟨11, 1, false⟩, ⟨12, 14, true⟩, ⟨14, 2, false⟩, ⟨15, 17, true⟩, ⟨17, 2, false⟩, ⟨2, 32, true⟩, ⟨18, 19, true⟩, ⟨19, 0, false⟩, ⟨22, 24, true⟩, ⟨24, 1, false⟩, ⟨31, 35, true⟩, ⟨32, 38, true⟩, ⟨36, 29, false⟩, ⟨37, 30, false⟩, ⟨30, 34, true⟩, ⟨38, 29, false⟩, ⟨29, 33, true⟩, ⟨33, 3, false⟩, ⟨34, 4, false⟩, ⟨4, 44, true⟩, ⟨0, 40, true⟩, ⟨35, 5, false⟩, ⟨5, 45, true⟩, ⟨1, 41, true⟩, ⟨3, 43, true⟩, ⟨40, 44, true⟩, ⟨41, 45, true⟩, ⟨39, 43, true⟩, ⟨44, 43, false⟩, ⟨43, 45, true⟩]⟩⟩

theorem no_five (ord : StrictOrder 12 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 5 2 :=
  fun profile => firstCoverDenied_of_stable_depth_two profile (first.sound (by decide +kernel) ord)

#print axioms no_five

end Target2469

namespace Target2470

def rows : Rows := [3960, 4008, 4048, 3072, 3840, 0, 0, 0, 0, 0, 0, 0]
private def first : FirstBeatCoverEntry := ⟨rows,⟨[1044, 2068, 2065, 2058, 276, 273, 33, 68, 514, 130], [⟨5, 48, true⟩, ⟨3, 46, true⟩, ⟨9, 10, true⟩, ⟨10, 0, false⟩, ⟨12, 14, true⟩, ⟨14, 2, false⟩, ⟨15, 16, true⟩, ⟨16, 1, false⟩, ⟨19, 23, true⟩, ⟨21, 24, true⟩, ⟨18, 22, true⟩, ⟨22, 6, false⟩, ⟨23, 7, false⟩, ⟨7, 50, true⟩, ⟨0, 43, true⟩, ⟨24, 8, false⟩, ⟨25, 27, true⟩, ⟨27, 1, false⟩, ⟨1, 44, true⟩, ⟨35, 41, true⟩, ⟨32, 39, true⟩, ⟨39, 41, true⟩, ⟨41, 8, false⟩, ⟨8, 51, true⟩, ⟨2, 45, true⟩, ⟨6, 49, true⟩, ⟨43, 50, true⟩, ⟨44, 48, true⟩, ⟨45, 51, true⟩, ⟨46, 48, true⟩, ⟨48, 42, false⟩, ⟨42, 49, true⟩, ⟨50, 49, false⟩, ⟨49, 51, true⟩]⟩, ⟨[1034, 1033, 2057, 1041, 532, 529, 258, 132, 34, 65], [⟨5, 38, true⟩, ⟨8, 31, true⟩, ⟨9, 11, true⟩, ⟨11, 1, false⟩, ⟨12, 13, true⟩, ⟨13, 0, false⟩, ⟨15, 17, true⟩, ⟨17, 2, false⟩, ⟨2, 28, true⟩, ⟨18, 20, true⟩, ⟨20, 1, false⟩, ⟨1, 34, true⟩, ⟨26, 30, true⟩, ⟨28, 31, true⟩, ⟨25, 29, true⟩, ⟨29, 6, false⟩, ⟨30, 7, false⟩, ⟨7, 40, true⟩, ⟨31, 6, false⟩, ⟨6, 39, true⟩, ⟨34, 38, true⟩, ⟨38, 36, false⟩, ⟨36, 37, true⟩, ⟨39, 40, true⟩, ⟨32, 33, true⟩, ⟨33, 0, false⟩, ⟨37, 4, false⟩, ⟨4, 47, true⟩, ⟨3, 46, true⟩, ⟨40, 0, false⟩, ⟨0, 43, true⟩, ⟨43, 47, true⟩, ⟨42, 46, true⟩, ⟨46, 47, true⟩]⟩⟩

theorem no_five (ord : StrictOrder 12 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 5 2 :=
  fun profile => firstCoverDenied_of_stable_depth_two profile (first.sound (by decide +kernel) ord)

#print axioms no_five

end Target2470

namespace Target2471

def rows : Rows := [3960, 4008, 4048, 3328, 3584, 0, 0, 0, 0, 0, 0, 0]
private def first : FirstBeatCoverEntry := ⟨rows,⟨[1041, 2068, 130, 33, 532, 260, 1034, 529, 68, 1033], [⟨4, 37, true⟩, ⟨5, 38, true⟩, ⟨3, 36, true⟩, ⟨9, 10, true⟩, ⟨10, 0, false⟩, ⟨12, 14, true⟩, ⟨14, 2, false⟩, ⟨15, 16, true⟩, ⟨16, 1, false⟩, ⟨1, 34, true⟩, ⟨18, 21, true⟩, ⟨21, 2, false⟩, ⟨26, 30, true⟩, ⟨28, 31, true⟩, ⟨25, 29, true⟩, ⟨29, 6, false⟩, ⟨30, 7, false⟩, ⟨7, 40, true⟩, ⟨0, 33, true⟩, ⟨31, 8, false⟩, ⟨8, 51, true⟩, ⟨2, 45, true⟩, ⟨33, 32, false⟩, ⟨34, 38, true⟩, ⟨36, 32, false⟩, ⟨37, 32, false⟩, ⟨38, 32, false⟩, ⟨32, 39, true⟩, ⟨39, 40, true⟩, ⟨40, 6, false⟩, ⟨6, 49, true⟩, ⟨45, 51, true⟩, ⟨42, 49, true⟩, ⟨49, 51, true⟩]⟩, ⟨[34, 2057, 265, 266, 2065, 65, 514, 1044, 132, 2058], [⟨7, 50, true⟩, ⟨8, 41, true⟩, ⟨9, 11, true⟩, ⟨11, 1, false⟩, ⟨12, 13, true⟩, ⟨13, 0, false⟩, ⟨15, 17, true⟩, ⟨17, 2, false⟩, ⟨2, 35, true⟩, ⟨19, 23, true⟩, ⟨20, 24, true⟩, ⟨18, 22, true⟩, ⟨22, 3, false⟩, ⟨23, 4, false⟩, ⟨4, 47, true⟩, ⟨0, 43, true⟩, ⟨24, 5, false⟩, ⟨5, 48, true⟩, ⟨3, 46, true⟩, ⟨25, 27, true⟩, ⟨27, 1, false⟩, ⟨1, 44, true⟩, ⟨35, 41, true⟩, ⟨32, 39, true⟩, ⟨39, 41, true⟩, ⟨41, 6, false⟩, ⟨6, 49, true⟩, ⟨43, 42, false⟩, ⟨44, 48, true⟩, ⟨46, 42, false⟩, ⟨47, 42, false⟩, ⟨48, 42, false⟩, ⟨42, 49, true⟩, ⟨49, 50, true⟩]⟩⟩

theorem no_five (ord : StrictOrder 12 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 5 2 :=
  fun profile => firstCoverDenied_of_stable_depth_two profile (first.sound (by decide +kernel) ord)

#print axioms no_five

end Target2471

namespace Target2490

def rows : Rows := [3992, 4072, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0]
private def first : FirstBeatCoverEntry := ⟨rows,⟨[2058, 130, 1033, 529, 521, 522, 1034, 68, 2057, 257, 36, 132], [⟨7, 31, true⟩, ⟨6, 30, true⟩, ⟨9, 11, true⟩, ⟨11, 2, false⟩, ⟨12, 14, true⟩, ⟨14, 2, false⟩, ⟨2, 18, true⟩, ⟨18, 15, false⟩, ⟨15, 17, true⟩, ⟨17, 1, false⟩, ⟨19, 20, true⟩, ⟨20, 0, false⟩, ⟨25, 29, true⟩, ⟨30, 31, true⟩, ⟨31, 24, false⟩, ⟨24, 28, true⟩, ⟨23, 27, true⟩, ⟨27, 3, false⟩, ⟨28, 4, false⟩, ⟨29, 5, false⟩, ⟨34, 38, true⟩, ⟨35, 39, true⟩, ⟨33, 37, true⟩, ⟨37, 3, false⟩, ⟨38, 4, false⟩, ⟨4, 48, true⟩, ⟨0, 44, true⟩, ⟨39, 5, false⟩, ⟨5, 49, true⟩, ⟨1, 45, true⟩, ⟨3, 47, true⟩, ⟨44, 48, true⟩, ⟨45, 49, true⟩, ⟨43, 47, true⟩, ⟨48, 47, false⟩, ⟨47, 49, true⟩]⟩, ⟨[1041, 129, 66, 1044, 532, 2065, 260, 34, 258, 2068], [⟨9, 10, true⟩, ⟨10, 1, false⟩, ⟨12, 13, true⟩, ⟨13, 1, false⟩, ⟨1, 21, true⟩, ⟨15, 16, true⟩, ⟨16, 0, false⟩, ⟨21, 19, false⟩, ⟨19, 22, true⟩, ⟨22, 2, false⟩, ⟨26, 32, true⟩, ⟨23, 30, true⟩, ⟨30, 32, true⟩, ⟨32, 8, false⟩, ⟨34, 41, true⟩, ⟨36, 42, true⟩, ⟨33, 40, true⟩, ⟨40, 6, false⟩, ⟨41, 7, false⟩, ⟨7, 51, true⟩, ⟨0, 44, true⟩, ⟨42, 8, false⟩, ⟨8, 52, true⟩, ⟨2, 46, true⟩, ⟨6, 50, true⟩, ⟨44, 51, true⟩, ⟨46, 52, true⟩, ⟨43, 50, true⟩, ⟨51, 50, false⟩, ⟨50, 52, true⟩]⟩⟩

theorem no_five (ord : StrictOrder 12 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 5 2 :=
  fun profile => firstCoverDenied_of_stable_depth_two profile (first.sound (by decide +kernel) ord)

#print axioms no_five

end Target2490

end FiniteTopology.MarkedOrder.ThirteenDeepSevenFiveTwo.BeatFreeTargets
