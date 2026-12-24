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

namespace Source012

def rows : Rows := [8120, 8168, 8176, 384, 7936, 7680, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[1058, 265, 138, 2084, 2068, 546, 2082, 4130, 137, 1060, 4132, 548, 1044, 68], [⟨5, 22, true⟩, ⟨13, 15, true⟩, ⟨15, 2, false⟩, ⟨17, 21, true⟩, ⟨18, 22, true⟩, ⟨16, 20, true⟩, ⟨20, 3, false⟩, ⟨21, 4, false⟩, ⟨4, 28, true⟩, ⟨0, 24, true⟩, ⟨24, 28, true⟩, ⟨23, 27, true⟩, ⟨27, 28, true⟩, ⟨28, 3, false⟩, ⟨3, 22, true⟩, ⟨22, 1, false⟩, ⟨35, 42, true⟩, ⟨36, 43, true⟩, ⟨33, 40, true⟩, ⟨40, 9, false⟩, ⟨42, 11, false⟩, ⟨43, 12, false⟩, ⟨46, 53, true⟩, ⟨48, 50, true⟩, ⟨57, 64, true⟩, ⟨59, 61, true⟩, ⟨6, 8, true⟩, ⟨8, 2, false⟩, ⟨50, 47, false⟩, ⟨47, 54, true⟩, ⟨44, 51, true⟩, ⟨51, 9, false⟩, ⟨53, 11, false⟩, ⟨54, 12, false⟩, ⟨61, 58, false⟩, ⟨58, 65, true⟩, ⟨55, 62, true⟩, ⟨62, 9, false⟩, ⟨64, 11, false⟩, ⟨11, 75, true⟩, ⟨1, 68, true⟩, ⟨65, 12, false⟩, ⟨12, 76, true⟩, ⟨2, 69, true⟩, ⟨9, 73, true⟩, ⟨68, 75, true⟩, ⟨69, 76, true⟩, ⟨66, 73, true⟩, ⟨75, 73, false⟩, ⟨73, 76, true⟩]⟩, ⟨[273, 4113, 1057, 266, 2065, 529, 1041, 4129, 2081, 4116, 532, 545, 276, 66, 132], [⟨5, 29, true⟩, ⟨3, 27, true⟩, ⟨13, 14, true⟩, ⟨14, 1, false⟩, ⟨1, 25, true⟩, ⟨16, 19, true⟩, ⟨19, 2, false⟩, ⟨24, 31, true⟩, ⟨25, 29, true⟩, ⟨26, 32, true⟩, ⟨27, 29, true⟩, ⟨29, 23, false⟩, ⟨23, 30, true⟩, ⟨30, 6, false⟩, ⟨31, 7, false⟩, ⟨32, 8, false⟩, ⟨36, 39, true⟩, ⟨40, 41, true⟩, ⟨48, 49, true⟩, ⟨51, 52, true⟩, ⟨44, 45, true⟩, ⟨45, 0, false⟩, ⟨49, 7, false⟩, ⟨52, 10, false⟩, ⟨59, 60, true⟩, ⟨62, 63, true⟩, ⟨55, 56, true⟩, ⟨56, 0, false⟩, ⟨60, 7, false⟩, ⟨63, 10, false⟩, ⟨69, 72, true⟩, ⟨2, 8, true⟩, ⟨8, 6, false⟩, ⟨39, 37, false⟩, ⟨37, 38, true⟩, ⟨33, 34, true⟩, ⟨34, 0, false⟩, ⟨38, 7, false⟩, ⟨7, 71, true⟩, ⟨6, 70, true⟩, ⟨41, 10, false⟩, ⟨10, 74, true⟩, ⟨0, 67, true⟩, ⟨9, 73, true⟩, ⟨67, 66, false⟩, ⟨70, 66, false⟩, ⟨71, 66, false⟩, ⟨72, 66, false⟩, ⟨66, 73, true⟩, ⟨73, 74, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source012

namespace Source013

def rows : Rows := [8184, 7976, 8176, 768, 7680, 7168, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[522, 4132, 2081, 1060, 1058, 4130, 4129, 2084, 1044, 2068, 2082, 260, 129, 68], [⟨5, 32, true⟩, ⟨3, 30, true⟩, ⟨13, 15, true⟩, ⟨15, 2, false⟩, ⟨16, 17, true⟩, ⟨17, 0, false⟩, ⟨19, 22, true⟩, ⟨22, 2, false⟩, ⟨28, 32, true⟩, ⟨26, 30, true⟩, ⟨30, 32, true⟩, ⟨32, 1, false⟩, ⟨38, 45, true⟩, ⟨40, 42, true⟩, ⟨48, 55, true⟩, ⟨49, 56, true⟩, ⟨51, 53, true⟩, ⟨6, 8, true⟩, ⟨8, 2, false⟩, ⟨42, 39, false⟩, ⟨39, 46, true⟩, ⟨36, 43, true⟩, ⟨43, 9, false⟩, ⟨45, 11, false⟩, ⟨46, 12, false⟩, ⟨53, 50, false⟩, ⟨50, 57, true⟩, ⟨47, 54, true⟩, ⟨54, 9, false⟩, ⟨55, 10, false⟩, ⟨10, 66, true⟩, ⟨0, 59, true⟩, ⟨56, 11, false⟩, ⟨11, 67, true⟩, ⟨1, 60, true⟩, ⟨57, 12, false⟩, ⟨12, 68, true⟩, ⟨2, 61, true⟩, ⟨9, 65, true⟩, ⟨59, 66, true⟩, ⟨60, 67, true⟩, ⟨61, 68, true⟩, ⟨58, 65, true⟩, ⟨66, 65, false⟩, ⟨67, 65, false⟩, ⟨65, 68, true⟩]⟩, ⟨[266, 1057, 529, 4116, 265, 532, 2065, 521, 4113, 1041, 65, 132], [⟨5, 25, true⟩, ⟨1, 21, true⟩, ⟨10, 44, true⟩, ⟨9, 43, true⟩, ⟨13, 14, true⟩, ⟨14, 0, false⟩, ⟨16, 18, true⟩, ⟨18, 2, false⟩, ⟨20, 24, true⟩, ⟨21, 25, true⟩, ⟨19, 23, true⟩, ⟨23, 3, false⟩, ⟨24, 4, false⟩, ⟨4, 31, true⟩, ⟨25, 3, false⟩, ⟨3, 30, true⟩, ⟨29, 35, true⟩, ⟨30, 31, true⟩, ⟨31, 27, false⟩, ⟨27, 34, true⟩, ⟨26, 33, true⟩, ⟨33, 6, false⟩, ⟨34, 7, false⟩, ⟨35, 8, false⟩, ⟨8, 64, true⟩, ⟨2, 61, true⟩, ⟨40, 41, true⟩, ⟨43, 44, true⟩, ⟨36, 37, true⟩, ⟨37, 0, false⟩, ⟨41, 7, false⟩, ⟨44, 0, false⟩, ⟨48, 52, true⟩, ⟨47, 51, true⟩, ⟨51, 52, true⟩, ⟨52, 7, false⟩, ⟨7, 63, true⟩, ⟨0, 59, true⟩, ⟨6, 62, true⟩, ⟨59, 63, true⟩, ⟨61, 64, true⟩, ⟨58, 62, true⟩, ⟨63, 62, false⟩, ⟨62, 64, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source013

namespace Source014

def rows : Rows := [8184, 7976, 8176, 7680, 768, 7168, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[2082, 68, 4129, 1057, 522, 4132, 2081, 1058, 1034, 132, 2084, 2058, 258, 1060], [⟨13, 15, true⟩, ⟨15, 2, false⟩, ⟨16, 18, true⟩, ⟨18, 2, false⟩, ⟨19, 21, true⟩, ⟨21, 1, false⟩, ⟨28, 32, true⟩, ⟨26, 30, true⟩, ⟨30, 32, true⟩, ⟨32, 5, false⟩, ⟨37, 44, true⟩, ⟨39, 46, true⟩, ⟨40, 42, true⟩, ⟨48, 55, true⟩, ⟨50, 57, true⟩, ⟨51, 53, true⟩, ⟨3, 5, true⟩, ⟨5, 1, false⟩, ⟨42, 38, false⟩, ⟨38, 45, true⟩, ⟨36, 43, true⟩, ⟨43, 9, false⟩, ⟨44, 10, false⟩, ⟨45, 11, false⟩, ⟨11, 56, true⟩, ⟨1, 49, true⟩, ⟨46, 12, false⟩, ⟨49, 47, false⟩, ⟨53, 47, false⟩, ⟨47, 54, true⟩, ⟨54, 9, false⟩, ⟨55, 10, false⟩, ⟨10, 66, true⟩, ⟨0, 59, true⟩, ⟨56, 9, false⟩, ⟨57, 12, false⟩, ⟨12, 68, true⟩, ⟨2, 61, true⟩, ⟨9, 65, true⟩, ⟨59, 66, true⟩, ⟨61, 68, true⟩, ⟨58, 65, true⟩, ⟨66, 65, false⟩, ⟨65, 68, true⟩]⟩, ⟨[2057, 4106, 529, 129, 273, 276, 4130, 521, 65, 1033, 4105, 532], [⟨5, 64, true⟩, ⟨11, 67, true⟩, ⟨1, 60, true⟩, ⟨9, 65, true⟩, ⟨13, 14, true⟩, ⟨14, 0, false⟩, ⟨16, 17, true⟩, ⟨17, 0, false⟩, ⟨20, 24, true⟩, ⟨22, 25, true⟩, ⟨19, 23, true⟩, ⟨23, 6, false⟩, ⟨24, 7, false⟩, ⟨7, 34, true⟩, ⟨25, 8, false⟩, ⟨8, 35, true⟩, ⟨2, 29, true⟩, ⟨6, 33, true⟩, ⟨29, 35, true⟩, ⟨30, 31, true⟩, ⟨33, 26, false⟩, ⟨34, 27, false⟩, ⟨27, 31, true⟩, ⟨35, 26, false⟩, ⟨26, 31, true⟩, ⟨31, 4, false⟩, ⟨37, 41, true⟩, ⟨36, 40, true⟩, ⟨40, 41, true⟩, ⟨41, 4, false⟩, ⟨48, 52, true⟩, ⟨47, 51, true⟩, ⟨51, 52, true⟩, ⟨52, 4, false⟩, ⟨4, 63, true⟩, ⟨0, 59, true⟩, ⟨3, 62, true⟩, ⟨59, 63, true⟩, ⟨60, 58, false⟩, ⟨62, 58, false⟩, ⟨63, 58, false⟩, ⟨64, 58, false⟩, ⟨58, 65, true⟩, ⟨65, 67, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source014

end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources
