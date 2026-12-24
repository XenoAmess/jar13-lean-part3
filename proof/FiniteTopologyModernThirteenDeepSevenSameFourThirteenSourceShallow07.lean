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

namespace Source094

def rows : Rows := [8184, 8168, 8176, 960, 7680, 7168, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[4132, 2082, 2084, 521, 4130, 266, 265, 74, 137, 4116, 138, 73, 1060, 1058, 1044], [⟨14, 18, true⟩, ⟨15, 19, true⟩, ⟨13, 17, true⟩, ⟨17, 3, false⟩, ⟨18, 4, false⟩, ⟨19, 5, false⟩, ⟨21, 25, true⟩, ⟨22, 26, true⟩, ⟨20, 24, true⟩, ⟨24, 3, false⟩, ⟨25, 4, false⟩, ⟨26, 5, false⟩, ⟨5, 33, true⟩, ⟨28, 32, true⟩, ⟨29, 33, true⟩, ⟨27, 31, true⟩, ⟨31, 3, false⟩, ⟨32, 4, false⟩, ⟨4, 39, true⟩, ⟨0, 35, true⟩, ⟨35, 39, true⟩, ⟨34, 38, true⟩, ⟨38, 39, true⟩, ⟨39, 3, false⟩, ⟨3, 33, true⟩, ⟨33, 1, false⟩, ⟨46, 53, true⟩, ⟨48, 50, true⟩, ⟨57, 64, true⟩, ⟨58, 65, true⟩, ⟨55, 62, true⟩, ⟨62, 9, false⟩, ⟨64, 11, false⟩, ⟨65, 12, false⟩, ⟨68, 75, true⟩, ⟨1, 11, true⟩, ⟨11, 9, false⟩, ⟨53, 51, false⟩, ⟨51, 54, true⟩, ⟨44, 47, true⟩, ⟨47, 2, false⟩, ⟨50, 8, false⟩, ⟨8, 72, true⟩, ⟨6, 70, true⟩, ⟨54, 12, false⟩, ⟨12, 76, true⟩, ⟨2, 69, true⟩, ⟨9, 73, true⟩, ⟨69, 66, false⟩, ⟨70, 72, true⟩, ⟨72, 66, false⟩, ⟨66, 73, true⟩, ⟨75, 73, false⟩, ⟨73, 76, true⟩]⟩, ⟨[4113, 532, 1057, 1041, 2065, 2081, 522, 4129, 2068, 529, 132, 68, 260], [⟨5, 40, true⟩, ⟨1, 36, true⟩, ⟨3, 38, true⟩, ⟨13, 16, true⟩, ⟨16, 2, false⟩, ⟨20, 23, true⟩, ⟨23, 2, false⟩, ⟨27, 30, true⟩, ⟨30, 2, false⟩, ⟨35, 42, true⟩, ⟨36, 40, true⟩, ⟨37, 43, true⟩, ⟨38, 40, true⟩, ⟨40, 34, false⟩, ⟨34, 41, true⟩, ⟨41, 6, false⟩, ⟨42, 7, false⟩, ⟨43, 8, false⟩, ⟨8, 61, true⟩, ⟨2, 58, true⟩, ⟨48, 49, true⟩, ⟨51, 52, true⟩, ⟨44, 45, true⟩, ⟨45, 0, false⟩, ⟨49, 7, false⟩, ⟨52, 10, false⟩, ⟨58, 61, true⟩, ⟨61, 59, false⟩, ⟨59, 60, true⟩, ⟨62, 63, true⟩, ⟨55, 56, true⟩, ⟨56, 0, false⟩, ⟨60, 7, false⟩, ⟨7, 71, true⟩, ⟨6, 70, true⟩, ⟨63, 10, false⟩, ⟨10, 74, true⟩, ⟨0, 67, true⟩, ⟨9, 73, true⟩, ⟨67, 66, false⟩, ⟨70, 71, true⟩, ⟨71, 66, false⟩, ⟨66, 73, true⟩, ⟨73, 74, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source094

namespace Source100

def rows : Rows := [8184, 8184, 7728, 7680, 4608, 7168, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[1057, 4105, 532, 521, 4129, 2081, 1033, 522, 4106, 2057, 530, 529, 258, 65, 129], [⟨7, 31, true⟩, ⟨8, 32, true⟩, ⟨9, 33, true⟩, ⟨2, 26, true⟩, ⟨6, 30, true⟩, ⟨14, 15, true⟩, ⟨15, 0, false⟩, ⟨17, 18, true⟩, ⟨18, 0, false⟩, ⟨20, 22, true⟩, ⟨22, 1, false⟩, ⟨26, 33, true⟩, ⟨30, 23, false⟩, ⟨31, 24, false⟩, ⟨24, 28, true⟩, ⟨32, 25, false⟩, ⟨25, 29, true⟩, ⟨33, 23, false⟩, ⟨23, 27, true⟩, ⟨27, 3, false⟩, ⟨28, 4, false⟩, ⟨29, 5, false⟩, ⟨5, 62, true⟩, ⟨1, 58, true⟩, ⟨38, 39, true⟩, ⟨41, 42, true⟩, ⟨34, 35, true⟩, ⟨35, 0, false⟩, ⟨39, 4, false⟩, ⟨42, 11, false⟩, ⟨49, 50, true⟩, ⟨52, 53, true⟩, ⟨45, 46, true⟩, ⟨46, 0, false⟩, ⟨50, 4, false⟩, ⟨4, 61, true⟩, ⟨3, 60, true⟩, ⟨53, 11, false⟩, ⟨11, 68, true⟩, ⟨0, 57, true⟩, ⟨10, 67, true⟩, ⟨57, 56, false⟩, ⟨58, 62, true⟩, ⟨60, 56, false⟩, ⟨61, 56, false⟩, ⟨62, 56, false⟩, ⟨56, 67, true⟩, ⟨67, 68, true⟩]⟩, ⟨[1060, 4114, 2058, 4130, 4113, 1058, 4132, 2082, 4116, 1034, 2084, 257, 130, 66], [⟨7, 64, true⟩, ⟨8, 65, true⟩, ⟨9, 66, true⟩, ⟨6, 63, true⟩, ⟨14, 16, true⟩, ⟨16, 1, false⟩, ⟨17, 19, true⟩, ⟨19, 1, false⟩, ⟨20, 21, true⟩, ⟨21, 0, false⟩, ⟨0, 57, true⟩, ⟨37, 44, true⟩, ⟨38, 40, true⟩, ⟨48, 55, true⟩, ⟨49, 51, true⟩, ⟨3, 5, true⟩, ⟨5, 1, false⟩, ⟨40, 36, false⟩, ⟨36, 43, true⟩, ⟨34, 41, true⟩, ⟨41, 10, false⟩, ⟨43, 12, false⟩, ⟨44, 13, false⟩, ⟨51, 47, false⟩, ⟨47, 54, true⟩, ⟨45, 52, true⟩, ⟨52, 10, false⟩, ⟨54, 12, false⟩, ⟨12, 69, true⟩, ⟨1, 58, true⟩, ⟨55, 13, false⟩, ⟨13, 70, true⟩, ⟨2, 59, true⟩, ⟨10, 67, true⟩, ⟨57, 64, true⟩, ⟨58, 56, false⟩, ⟨59, 56, false⟩, ⟨63, 56, false⟩, ⟨64, 56, false⟩, ⟨65, 56, false⟩, ⟨66, 56, false⟩, ⟨56, 67, true⟩, ⟨69, 67, false⟩, ⟨67, 70, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source100

namespace Source101

def rows : Rows := [8184, 8184, 7984, 7936, 4352, 7680, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[1058, 265, 4113, 2058, 273, 1034, 522, 521, 4116, 1033, 276, 2057, 66, 130, 4105, 4106], [⟨12, 51, true⟩, ⟨10, 49, true⟩, ⟨14, 16, true⟩, ⟨16, 1, false⟩, ⟨17, 19, true⟩, ⟨19, 1, false⟩, ⟨23, 30, true⟩, ⟨24, 25, true⟩, ⟨32, 36, true⟩, ⟨33, 37, true⟩, ⟨31, 35, true⟩, ⟨35, 3, false⟩, ⟨36, 4, false⟩, ⟨37, 5, false⟩, ⟨43, 47, true⟩, ⟨49, 51, true⟩, ⟨51, 44, false⟩, ⟨44, 48, true⟩, ⟨42, 46, true⟩, ⟨46, 3, false⟩, ⟨47, 4, false⟩, ⟨48, 5, false⟩, ⟨54, 58, true⟩, ⟨55, 59, true⟩, ⟨53, 57, true⟩, ⟨57, 3, false⟩, ⟨58, 4, false⟩, ⟨59, 5, false⟩, ⟨5, 70, true⟩, ⟨1, 66, true⟩, ⟨66, 70, true⟩, ⟨67, 74, true⟩, ⟨2, 9, true⟩, ⟨9, 6, false⟩, ⟨30, 27, false⟩, ⟨27, 28, true⟩, ⟨20, 21, true⟩, ⟨21, 0, false⟩, ⟨25, 4, false⟩, ⟨4, 69, true⟩, ⟨3, 68, true⟩, ⟨28, 7, false⟩, ⟨7, 72, true⟩, ⟨0, 65, true⟩, ⟨6, 71, true⟩, ⟨65, 64, false⟩, ⟨68, 64, false⟩, ⟨69, 64, false⟩, ⟨70, 64, false⟩, ⟨64, 71, true⟩, ⟨72, 71, false⟩, ⟨71, 74, true⟩]⟩, ⟨[274, 548, 4130, 129, 2084, 266, 1057, 4129, 545, 546, 2081, 2082, 1060, 4132, 4114, 65], [⟨5, 26, true⟩, ⟨3, 24, true⟩, ⟨14, 15, true⟩, ⟨15, 0, false⟩, ⟨17, 18, true⟩, ⟨18, 0, false⟩, ⟨24, 26, true⟩, ⟨26, 22, false⟩, ⟨22, 29, true⟩, ⟨20, 27, true⟩, ⟨27, 29, true⟩, ⟨29, 8, false⟩, ⟨8, 73, true⟩, ⟨6, 71, true⟩, ⟨32, 39, true⟩, ⟨33, 40, true⟩, ⟨34, 41, true⟩, ⟨31, 38, true⟩, ⟨38, 10, false⟩, ⟨39, 11, false⟩, ⟨40, 12, false⟩, ⟨41, 13, false⟩, ⟨43, 50, true⟩, ⟨45, 52, true⟩, ⟨42, 49, true⟩, ⟨49, 10, false⟩, ⟨50, 11, false⟩, ⟨52, 13, false⟩, ⟨54, 61, true⟩, ⟨55, 62, true⟩, ⟨56, 63, true⟩, ⟨53, 60, true⟩, ⟨60, 10, false⟩, ⟨61, 11, false⟩, ⟨11, 76, true⟩, ⟨0, 65, true⟩, ⟨62, 12, false⟩, ⟨12, 77, true⟩, ⟨1, 66, true⟩, ⟨63, 13, false⟩, ⟨13, 78, true⟩, ⟨2, 67, true⟩, ⟨10, 75, true⟩, ⟨65, 76, true⟩, ⟨66, 64, false⟩, ⟨67, 78, true⟩, ⟨71, 73, true⟩, ⟨73, 64, false⟩, ⟨64, 75, true⟩, ⟨76, 75, false⟩, ⟨77, 75, false⟩, ⟨75, 78, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source101

end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources
