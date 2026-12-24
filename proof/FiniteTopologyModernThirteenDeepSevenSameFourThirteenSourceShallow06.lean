module

public import FiniteTopologyCategoryDepthSupport
public import FiniteTopologyDeepEightBeatFreeNormalForm
public import FiniteTopologyModernFirstBeatCoverEntry

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources

open Topology

set_option maxHeartbeats 0
set_option maxRecDepth 95000
set_option linter.style.haveILetI false

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    Fintype (CategoryOrder ord) := inferInstanceAs (Fintype (Fin n))
local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    DecidableEq (CategoryOrder ord) := inferInstanceAs (DecidableEq (Fin n))

namespace Source066

def rows : Rows := [8120, 8168, 8176, 896, 7680, 7168, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[2065, 1057, 2068, 532, 1058, 1041, 4113, 4116, 529, 2081, 4129, 521, 68, 260, 132], [⟨4, 35, true⟩, ⟨3, 34, true⟩, ⟨11, 49, true⟩, ⟨1, 42, true⟩, ⟨13, 15, true⟩, ⟨15, 2, false⟩, ⟨16, 19, true⟩, ⟨19, 2, false⟩, ⟨23, 26, true⟩, ⟨26, 2, false⟩, ⟨33, 39, true⟩, ⟨34, 35, true⟩, ⟨35, 31, false⟩, ⟨31, 38, true⟩, ⟨30, 37, true⟩, ⟨37, 6, false⟩, ⟨38, 7, false⟩, ⟨39, 8, false⟩, ⟨42, 49, true⟩, ⟨44, 45, true⟩, ⟨49, 47, false⟩, ⟨47, 48, true⟩, ⟨40, 41, true⟩, ⟨41, 0, false⟩, ⟨45, 7, false⟩, ⟨48, 10, false⟩, ⟨54, 57, true⟩, ⟨58, 59, true⟩, ⟨65, 68, true⟩, ⟨2, 8, true⟩, ⟨8, 6, false⟩, ⟨57, 55, false⟩, ⟨55, 56, true⟩, ⟨51, 52, true⟩, ⟨52, 0, false⟩, ⟨56, 7, false⟩, ⟨7, 67, true⟩, ⟨6, 66, true⟩, ⟨59, 10, false⟩, ⟨10, 70, true⟩, ⟨0, 63, true⟩, ⟨9, 69, true⟩, ⟨63, 62, false⟩, ⟨66, 62, false⟩, ⟨67, 62, false⟩, ⟨68, 62, false⟩, ⟨62, 69, true⟩, ⟨69, 70, true⟩]⟩, ⟨[4130, 1044, 4132, 2082, 2084, 138, 265, 137, 522, 266, 1060, 66], [⟨8, 46, true⟩, ⟨6, 44, true⟩, ⟨13, 14, true⟩, ⟨14, 1, false⟩, ⟨17, 21, true⟩, ⟨18, 22, true⟩, ⟨16, 20, true⟩, ⟨20, 3, false⟩, ⟨21, 4, false⟩, ⟨4, 28, true⟩, ⟨0, 24, true⟩, ⟨22, 5, false⟩, ⟨24, 28, true⟩, ⟨25, 29, true⟩, ⟨23, 27, true⟩, ⟨27, 3, false⟩, ⟨28, 3, false⟩, ⟨29, 5, false⟩, ⟨5, 36, true⟩, ⟨3, 34, true⟩, ⟨32, 36, true⟩, ⟨30, 34, true⟩, ⟨34, 36, true⟩, ⟨36, 1, false⟩, ⟨44, 46, true⟩, ⟨46, 43, false⟩, ⟨43, 50, true⟩, ⟨40, 47, true⟩, ⟨47, 50, true⟩, ⟨50, 12, false⟩, ⟨53, 60, true⟩, ⟨54, 61, true⟩, ⟨51, 58, true⟩, ⟨58, 9, false⟩, ⟨60, 11, false⟩, ⟨11, 71, true⟩, ⟨1, 64, true⟩, ⟨61, 12, false⟩, ⟨12, 72, true⟩, ⟨2, 65, true⟩, ⟨9, 69, true⟩, ⟨64, 71, true⟩, ⟨65, 72, true⟩, ⟨62, 69, true⟩, ⟨71, 69, false⟩, ⟨69, 72, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source066

namespace Source084

def rows : Rows := [8184, 8104, 8176, 896, 7680, 7168, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[2065, 1057, 2068, 532, 1058, 1041, 4113, 4116, 529, 2081, 4129, 521, 68, 260, 132], [⟨4, 35, true⟩, ⟨3, 34, true⟩, ⟨11, 49, true⟩, ⟨1, 42, true⟩, ⟨13, 15, true⟩, ⟨15, 2, false⟩, ⟨16, 19, true⟩, ⟨19, 2, false⟩, ⟨23, 26, true⟩, ⟨26, 2, false⟩, ⟨33, 39, true⟩, ⟨34, 35, true⟩, ⟨35, 31, false⟩, ⟨31, 38, true⟩, ⟨30, 37, true⟩, ⟨37, 6, false⟩, ⟨38, 7, false⟩, ⟨39, 8, false⟩, ⟨42, 49, true⟩, ⟨44, 45, true⟩, ⟨49, 47, false⟩, ⟨47, 48, true⟩, ⟨40, 41, true⟩, ⟨41, 0, false⟩, ⟨45, 7, false⟩, ⟨48, 10, false⟩, ⟨54, 57, true⟩, ⟨58, 59, true⟩, ⟨65, 68, true⟩, ⟨2, 8, true⟩, ⟨8, 6, false⟩, ⟨57, 55, false⟩, ⟨55, 56, true⟩, ⟨51, 52, true⟩, ⟨52, 0, false⟩, ⟨56, 7, false⟩, ⟨7, 67, true⟩, ⟨6, 66, true⟩, ⟨59, 10, false⟩, ⟨10, 70, true⟩, ⟨0, 63, true⟩, ⟨9, 69, true⟩, ⟨63, 62, false⟩, ⟨66, 62, false⟩, ⟨67, 62, false⟩, ⟨68, 62, false⟩, ⟨62, 69, true⟩, ⟨69, 70, true⟩]⟩, ⟨[4130, 1044, 4132, 2082, 2084, 138, 265, 137, 522, 266, 1060, 65], [⟨8, 46, true⟩, ⟨6, 44, true⟩, ⟨13, 14, true⟩, ⟨14, 0, false⟩, ⟨17, 21, true⟩, ⟨18, 22, true⟩, ⟨16, 20, true⟩, ⟨20, 3, false⟩, ⟨21, 4, false⟩, ⟨4, 28, true⟩, ⟨0, 24, true⟩, ⟨22, 5, false⟩, ⟨24, 28, true⟩, ⟨25, 29, true⟩, ⟨23, 27, true⟩, ⟨27, 3, false⟩, ⟨28, 3, false⟩, ⟨29, 5, false⟩, ⟨5, 36, true⟩, ⟨3, 34, true⟩, ⟨32, 36, true⟩, ⟨30, 34, true⟩, ⟨34, 36, true⟩, ⟨36, 1, false⟩, ⟨44, 46, true⟩, ⟨46, 43, false⟩, ⟨43, 50, true⟩, ⟨40, 47, true⟩, ⟨47, 50, true⟩, ⟨50, 12, false⟩, ⟨53, 60, true⟩, ⟨54, 61, true⟩, ⟨51, 58, true⟩, ⟨58, 9, false⟩, ⟨60, 11, false⟩, ⟨11, 71, true⟩, ⟨1, 64, true⟩, ⟨61, 12, false⟩, ⟨12, 72, true⟩, ⟨2, 65, true⟩, ⟨9, 69, true⟩, ⟨64, 71, true⟩, ⟨65, 72, true⟩, ⟨62, 69, true⟩, ⟨71, 69, false⟩, ⟨69, 72, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source084

namespace Source092

def rows : Rows := [8184, 8168, 8176, 448, 7936, 7680, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[1057, 138, 546, 1041, 273, 1058, 132, 2065, 4129, 545, 2081, 68, 4130, 4113, 529, 2082], [⟨5, 26, true⟩, ⟨3, 24, true⟩, ⟨13, 16, true⟩, ⟨16, 2, false⟩, ⟨2, 23, true⟩, ⟨22, 26, true⟩, ⟨23, 20, false⟩, ⟨20, 24, true⟩, ⟨24, 26, true⟩, ⟨26, 1, false⟩, ⟨28, 35, true⟩, ⟨27, 34, true⟩, ⟨34, 35, true⟩, ⟨35, 7, false⟩, ⟨39, 46, true⟩, ⟨41, 42, true⟩, ⟨50, 57, true⟩, ⟨52, 53, true⟩, ⟨61, 68, true⟩, ⟨63, 64, true⟩, ⟨72, 79, true⟩, ⟨1, 11, true⟩, ⟨11, 9, false⟩, ⟨46, 44, false⟩, ⟨44, 45, true⟩, ⟨37, 38, true⟩, ⟨38, 0, false⟩, ⟨42, 7, false⟩, ⟨45, 10, false⟩, ⟨57, 55, false⟩, ⟨55, 56, true⟩, ⟨48, 49, true⟩, ⟨49, 0, false⟩, ⟨53, 7, false⟩, ⟨56, 10, false⟩, ⟨68, 66, false⟩, ⟨66, 67, true⟩, ⟨59, 60, true⟩, ⟨60, 0, false⟩, ⟨64, 7, false⟩, ⟨7, 75, true⟩, ⟨6, 74, true⟩, ⟨67, 10, false⟩, ⟨10, 78, true⟩, ⟨0, 71, true⟩, ⟨9, 77, true⟩, ⟨71, 70, false⟩, ⟨74, 75, true⟩, ⟨75, 70, false⟩, ⟨70, 77, true⟩, ⟨78, 77, false⟩, ⟨77, 79, true⟩]⟩, ⟨[532, 4132, 2068, 266, 276, 137, 2084, 73, 265, 74, 1060, 4116, 548, 1044], [⟨14, 18, true⟩, ⟨15, 19, true⟩, ⟨13, 17, true⟩, ⟨17, 3, false⟩, ⟨18, 4, false⟩, ⟨19, 5, false⟩, ⟨5, 33, true⟩, ⟨1, 29, true⟩, ⟨21, 25, true⟩, ⟨20, 24, true⟩, ⟨24, 25, true⟩, ⟨25, 4, false⟩, ⟨4, 32, true⟩, ⟨0, 28, true⟩, ⟨3, 31, true⟩, ⟨28, 32, true⟩, ⟨29, 33, true⟩, ⟨30, 36, true⟩, ⟨31, 27, false⟩, ⟨32, 27, false⟩, ⟨33, 27, false⟩, ⟨27, 34, true⟩, ⟨34, 36, true⟩, ⟨36, 8, false⟩, ⟨41, 43, true⟩, ⟨44, 47, true⟩, ⟨37, 40, true⟩, ⟨40, 2, false⟩, ⟨43, 8, false⟩, ⟨47, 12, false⟩, ⟨52, 54, true⟩, ⟨55, 58, true⟩, ⟨48, 51, true⟩, ⟨51, 2, false⟩, ⟨54, 8, false⟩, ⟨58, 12, false⟩, ⟨63, 65, true⟩, ⟨66, 69, true⟩, ⟨59, 62, true⟩, ⟨62, 2, false⟩, ⟨65, 8, false⟩, ⟨8, 76, true⟩, ⟨6, 74, true⟩, ⟨69, 12, false⟩, ⟨12, 80, true⟩, ⟨2, 73, true⟩, ⟨9, 77, true⟩, ⟨73, 70, false⟩, ⟨74, 76, true⟩, ⟨76, 70, false⟩, ⟨70, 77, true⟩, ⟨77, 80, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source092

end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources
