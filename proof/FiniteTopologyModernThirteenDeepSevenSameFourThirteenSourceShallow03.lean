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

namespace Source020

def rows : Rows := [8184, 8104, 8176, 7936, 384, 7680, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[4106, 265, 273, 2058, 1034, 1033, 2057, 545, 148, 4105, 145, 266, 521, 68], [⟨8, 22, true⟩, ⟨10, 41, true⟩, ⟨9, 40, true⟩, ⟨13, 15, true⟩, ⟨15, 2, false⟩, ⟨2, 19, true⟩, ⟨17, 21, true⟩, ⟨19, 22, true⟩, ⟨16, 20, true⟩, ⟨20, 6, false⟩, ⟨21, 7, false⟩, ⟨7, 31, true⟩, ⟨22, 6, false⟩, ⟨6, 30, true⟩, ⟨25, 29, true⟩, ⟨30, 31, true⟩, ⟨31, 24, false⟩, ⟨24, 28, true⟩, ⟨23, 27, true⟩, ⟨27, 3, false⟩, ⟨28, 4, false⟩, ⟨29, 5, false⟩, ⟨37, 38, true⟩, ⟨40, 41, true⟩, ⟨33, 34, true⟩, ⟨34, 0, false⟩, ⟨38, 4, false⟩, ⟨41, 0, false⟩, ⟨45, 49, true⟩, ⟨46, 50, true⟩, ⟨44, 48, true⟩, ⟨48, 3, false⟩, ⟨49, 4, false⟩, ⟨50, 5, false⟩, ⟨56, 60, true⟩, ⟨57, 61, true⟩, ⟨55, 59, true⟩, ⟨59, 3, false⟩, ⟨60, 4, false⟩, ⟨4, 71, true⟩, ⟨0, 67, true⟩, ⟨61, 5, false⟩, ⟨5, 72, true⟩, ⟨1, 68, true⟩, ⟨3, 70, true⟩, ⟨67, 71, true⟩, ⟨68, 72, true⟩, ⟨66, 70, true⟩, ⟨71, 70, false⟩, ⟨70, 72, true⟩]⟩, ⟨[4132, 1060, 4129, 1058, 276, 1057, 546, 2081, 2082, 2084, 4130, 522, 548, 65, 130], [⟨5, 39, true⟩, ⟨3, 37, true⟩, ⟨8, 32, true⟩, ⟨6, 30, true⟩, ⟨13, 14, true⟩, ⟨14, 0, false⟩, ⟨16, 18, true⟩, ⟨18, 1, false⟩, ⟨26, 32, true⟩, ⟨23, 30, true⟩, ⟨30, 32, true⟩, ⟨32, 2, false⟩, ⟨36, 43, true⟩, ⟨37, 39, true⟩, ⟨39, 35, false⟩, ⟨35, 42, true⟩, ⟨33, 40, true⟩, ⟨40, 9, false⟩, ⟨42, 11, false⟩, ⟨43, 12, false⟩, ⟨45, 52, true⟩, ⟨46, 53, true⟩, ⟨47, 54, true⟩, ⟨44, 51, true⟩, ⟨51, 9, false⟩, ⟨52, 10, false⟩, ⟨53, 11, false⟩, ⟨54, 12, false⟩, ⟨56, 63, true⟩, ⟨57, 64, true⟩, ⟨58, 65, true⟩, ⟨55, 62, true⟩, ⟨62, 9, false⟩, ⟨63, 10, false⟩, ⟨10, 74, true⟩, ⟨0, 67, true⟩, ⟨64, 11, false⟩, ⟨11, 75, true⟩, ⟨1, 68, true⟩, ⟨65, 12, false⟩, ⟨12, 76, true⟩, ⟨2, 69, true⟩, ⟨9, 73, true⟩, ⟨67, 74, true⟩, ⟨68, 75, true⟩, ⟨69, 76, true⟩, ⟨66, 73, true⟩, ⟨74, 73, false⟩, ⟨75, 73, false⟩, ⟨73, 76, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source020

namespace Source022

def rows : Rows := [8184, 8168, 8176, 640, 7936, 7168, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[2068, 522, 2065, 66, 137, 521, 1044, 4129, 529, 273, 1041, 276, 138, 1057, 4113, 2081], [⟨13, 15, true⟩, ⟨15, 1, false⟩, ⟨18, 22, true⟩, ⟨19, 23, true⟩, ⟨17, 21, true⟩, ⟨21, 3, false⟩, ⟨22, 4, false⟩, ⟨4, 36, true⟩, ⟨23, 5, false⟩, ⟨5, 37, true⟩, ⟨1, 33, true⟩, ⟨3, 35, true⟩, ⟨25, 29, true⟩, ⟨27, 30, true⟩, ⟨24, 28, true⟩, ⟨28, 6, false⟩, ⟨29, 7, false⟩, ⟨30, 8, false⟩, ⟨33, 37, true⟩, ⟨35, 31, false⟩, ⟨36, 32, false⟩, ⟨32, 39, true⟩, ⟨37, 31, false⟩, ⟨31, 38, true⟩, ⟨38, 39, true⟩, ⟨39, 7, false⟩, ⟨44, 47, true⟩, ⟨48, 49, true⟩, ⟨55, 58, true⟩, ⟨2, 8, true⟩, ⟨8, 6, false⟩, ⟨47, 45, false⟩, ⟨45, 46, true⟩, ⟨41, 42, true⟩, ⟨42, 0, false⟩, ⟨46, 7, false⟩, ⟨49, 10, false⟩, ⟨58, 56, false⟩, ⟨56, 57, true⟩, ⟨59, 60, true⟩, ⟨52, 53, true⟩, ⟨53, 0, false⟩, ⟨57, 7, false⟩, ⟨7, 68, true⟩, ⟨6, 67, true⟩, ⟨60, 10, false⟩, ⟨10, 71, true⟩, ⟨0, 64, true⟩, ⟨9, 70, true⟩, ⟨64, 63, false⟩, ⟨67, 68, true⟩, ⟨68, 63, false⟩, ⟨63, 70, true⟩, ⟨70, 71, true⟩]⟩, ⟨[258, 1058, 4132, 4130, 1060, 65, 4116, 2082, 532, 132, 68, 2084], [⟨0, 14, true⟩, ⟨14, 13, false⟩, ⟨13, 16, true⟩, ⟨16, 2, false⟩, ⟨17, 20, true⟩, ⟨20, 2, false⟩, ⟨24, 26, true⟩, ⟨26, 1, false⟩, ⟨34, 40, true⟩, ⟨31, 38, true⟩, ⟨38, 40, true⟩, ⟨40, 8, false⟩, ⟨8, 69, true⟩, ⟨6, 67, true⟩, ⟨43, 50, true⟩, ⟨44, 51, true⟩, ⟨41, 48, true⟩, ⟨48, 9, false⟩, ⟨50, 11, false⟩, ⟨51, 12, false⟩, ⟨54, 61, true⟩, ⟨55, 62, true⟩, ⟨52, 59, true⟩, ⟨59, 9, false⟩, ⟨61, 11, false⟩, ⟨11, 72, true⟩, ⟨1, 65, true⟩, ⟨62, 12, false⟩, ⟨12, 73, true⟩, ⟨2, 66, true⟩, ⟨9, 70, true⟩, ⟨65, 72, true⟩, ⟨66, 63, false⟩, ⟨67, 69, true⟩, ⟨69, 63, false⟩, ⟨63, 70, true⟩, ⟨72, 70, false⟩, ⟨70, 73, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source022

namespace Source024

def rows : Rows := [8184, 8168, 8176, 576, 8064, 7168, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[2068, 4116, 273, 2084, 4132, 521, 2065, 74, 2081, 1060, 522, 529, 276, 73, 130], [⟨10, 63, true⟩, ⟨14, 18, true⟩, ⟨15, 19, true⟩, ⟨13, 17, true⟩, ⟨17, 3, false⟩, ⟨18, 4, false⟩, ⟨4, 39, true⟩, ⟨19, 5, false⟩, ⟨5, 40, true⟩, ⟨3, 38, true⟩, ⟨20, 22, true⟩, ⟨22, 1, false⟩, ⟨1, 36, true⟩, ⟨28, 32, true⟩, ⟨30, 33, true⟩, ⟨27, 31, true⟩, ⟨31, 6, false⟩, ⟨32, 7, false⟩, ⟨33, 8, false⟩, ⟨36, 40, true⟩, ⟨38, 34, false⟩, ⟨39, 35, false⟩, ⟨35, 42, true⟩, ⟨40, 34, false⟩, ⟨34, 41, true⟩, ⟨41, 42, true⟩, ⟨42, 7, false⟩, ⟨7, 60, true⟩, ⟨0, 56, true⟩, ⟨47, 54, true⟩, ⟨44, 51, true⟩, ⟨51, 54, true⟩, ⟨54, 12, false⟩, ⟨56, 55, false⟩, ⟨60, 59, false⟩, ⟨59, 61, true⟩, ⟨63, 62, false⟩, ⟨62, 65, true⟩, ⟨55, 58, true⟩, ⟨58, 2, false⟩, ⟨61, 8, false⟩, ⟨8, 72, true⟩, ⟨6, 70, true⟩, ⟨65, 12, false⟩, ⟨12, 76, true⟩, ⟨2, 69, true⟩, ⟨9, 73, true⟩, ⟨69, 66, false⟩, ⟨70, 72, true⟩, ⟨72, 66, false⟩, ⟨66, 73, true⟩, ⟨73, 76, true⟩]⟩, ⟨[1044, 4129, 1057, 1058, 2082, 532, 4130, 1041, 148, 4113, 145, 68, 258], [⟨13, 16, true⟩, ⟨16, 2, false⟩, ⟨21, 25, true⟩, ⟨23, 26, true⟩, ⟨20, 24, true⟩, ⟨24, 6, false⟩, ⟨25, 7, false⟩, ⟨26, 8, false⟩, ⟨27, 29, true⟩, ⟨29, 1, false⟩, ⟨37, 43, true⟩, ⟨34, 41, true⟩, ⟨41, 43, true⟩, ⟨43, 8, false⟩, ⟨8, 50, true⟩, ⟨2, 47, true⟩, ⟨46, 53, true⟩, ⟨47, 50, true⟩, ⟨50, 48, false⟩, ⟨48, 49, true⟩, ⟨57, 64, true⟩, ⟨55, 62, true⟩, ⟨62, 64, true⟩, ⟨64, 11, false⟩, ⟨68, 75, true⟩, ⟨1, 11, true⟩, ⟨11, 9, false⟩, ⟨53, 51, false⟩, ⟨51, 52, true⟩, ⟨44, 45, true⟩, ⟨45, 0, false⟩, ⟨49, 7, false⟩, ⟨7, 71, true⟩, ⟨6, 70, true⟩, ⟨52, 10, false⟩, ⟨10, 74, true⟩, ⟨0, 67, true⟩, ⟨9, 73, true⟩, ⟨67, 66, false⟩, ⟨70, 71, true⟩, ⟨71, 66, false⟩, ⟨66, 73, true⟩, ⟨74, 73, false⟩, ⟨73, 75, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source024

end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources
