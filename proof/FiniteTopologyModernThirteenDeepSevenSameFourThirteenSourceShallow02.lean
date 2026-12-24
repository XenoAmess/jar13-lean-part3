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

namespace Source016

def rows : Rows := [8184, 8104, 8176, 640, 7936, 7168, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[4116, 132, 68, 521, 2068, 4132, 137, 2084, 258, 1060, 1044, 522], [⟨5, 36, true⟩, ⟨13, 15, true⟩, ⟨15, 2, false⟩, ⟨17, 21, true⟩, ⟨20, 21, true⟩, ⟨23, 25, true⟩, ⟨25, 1, false⟩, ⟨1, 32, true⟩, ⟨31, 35, true⟩, ⟨0, 4, true⟩, ⟨4, 3, false⟩, ⟨32, 36, true⟩, ⟨30, 34, true⟩, ⟨34, 3, false⟩, ⟨35, 3, false⟩, ⟨36, 3, false⟩, ⟨3, 21, true⟩, ⟨21, 16, false⟩, ⟨16, 19, true⟩, ⟨19, 2, false⟩, ⟨44, 46, true⟩, ⟨47, 50, true⟩, ⟨40, 43, true⟩, ⟨43, 2, false⟩, ⟨46, 8, false⟩, ⟨50, 12, false⟩, ⟨55, 57, true⟩, ⟨58, 61, true⟩, ⟨51, 54, true⟩, ⟨54, 2, false⟩, ⟨57, 8, false⟩, ⟨8, 68, true⟩, ⟨6, 66, true⟩, ⟨61, 12, false⟩, ⟨12, 72, true⟩, ⟨2, 65, true⟩, ⟨9, 69, true⟩, ⟨65, 62, false⟩, ⟨66, 68, true⟩, ⟨68, 62, false⟩, ⟨62, 69, true⟩, ⟨69, 72, true⟩]⟩, ⟨[4129, 273, 138, 2081, 65, 2082, 1057, 2065, 529, 532, 4130, 4113, 1058, 276, 1041], [⟨5, 22, true⟩, ⟨3, 20, true⟩, ⟨13, 14, true⟩, ⟨14, 0, false⟩, ⟨18, 22, true⟩, ⟨16, 20, true⟩, ⟨20, 22, true⟩, ⟨22, 1, false⟩, ⟨24, 28, true⟩, ⟨26, 29, true⟩, ⟨23, 27, true⟩, ⟨27, 6, false⟩, ⟨28, 7, false⟩, ⟨29, 8, false⟩, ⟨8, 39, true⟩, ⟨2, 33, true⟩, ⟨31, 38, true⟩, ⟨33, 39, true⟩, ⟨30, 37, true⟩, ⟨37, 6, false⟩, ⟨38, 7, false⟩, ⟨39, 6, false⟩, ⟨42, 49, true⟩, ⟨44, 45, true⟩, ⟨53, 60, true⟩, ⟨55, 56, true⟩, ⟨64, 71, true⟩, ⟨1, 11, true⟩, ⟨11, 9, false⟩, ⟨49, 47, false⟩, ⟨47, 48, true⟩, ⟨40, 41, true⟩, ⟨41, 0, false⟩, ⟨45, 7, false⟩, ⟨48, 10, false⟩, ⟨60, 58, false⟩, ⟨58, 59, true⟩, ⟨51, 52, true⟩, ⟨52, 0, false⟩, ⟨56, 7, false⟩, ⟨7, 67, true⟩, ⟨6, 66, true⟩, ⟨59, 10, false⟩, ⟨10, 70, true⟩, ⟨0, 63, true⟩, ⟨9, 69, true⟩, ⟨63, 62, false⟩, ⟨66, 67, true⟩, ⟨67, 62, false⟩, ⟨62, 69, true⟩, ⟨70, 69, false⟩, ⟨69, 71, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source016

namespace Source017

def rows : Rows := [8184, 8104, 8176, 384, 7936, 7680, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[1058, 265, 138, 2084, 2068, 546, 2082, 4130, 137, 1060, 4132, 548, 1044, 68], [⟨5, 22, true⟩, ⟨13, 15, true⟩, ⟨15, 2, false⟩, ⟨17, 21, true⟩, ⟨18, 22, true⟩, ⟨16, 20, true⟩, ⟨20, 3, false⟩, ⟨21, 4, false⟩, ⟨4, 28, true⟩, ⟨0, 24, true⟩, ⟨24, 28, true⟩, ⟨23, 27, true⟩, ⟨27, 28, true⟩, ⟨28, 3, false⟩, ⟨3, 22, true⟩, ⟨22, 1, false⟩, ⟨35, 42, true⟩, ⟨36, 43, true⟩, ⟨33, 40, true⟩, ⟨40, 9, false⟩, ⟨42, 11, false⟩, ⟨43, 12, false⟩, ⟨46, 53, true⟩, ⟨48, 50, true⟩, ⟨57, 64, true⟩, ⟨59, 61, true⟩, ⟨6, 8, true⟩, ⟨8, 2, false⟩, ⟨50, 47, false⟩, ⟨47, 54, true⟩, ⟨44, 51, true⟩, ⟨51, 9, false⟩, ⟨53, 11, false⟩, ⟨54, 12, false⟩, ⟨61, 58, false⟩, ⟨58, 65, true⟩, ⟨55, 62, true⟩, ⟨62, 9, false⟩, ⟨64, 11, false⟩, ⟨11, 75, true⟩, ⟨1, 68, true⟩, ⟨65, 12, false⟩, ⟨12, 76, true⟩, ⟨2, 69, true⟩, ⟨9, 73, true⟩, ⟨68, 75, true⟩, ⟨69, 76, true⟩, ⟨66, 73, true⟩, ⟨75, 73, false⟩, ⟨73, 76, true⟩]⟩, ⟨[273, 4113, 1057, 266, 2065, 529, 1041, 4129, 2081, 4116, 532, 545, 276, 65, 132], [⟨5, 29, true⟩, ⟨1, 25, true⟩, ⟨3, 27, true⟩, ⟨13, 14, true⟩, ⟨14, 0, false⟩, ⟨16, 19, true⟩, ⟨19, 2, false⟩, ⟨24, 31, true⟩, ⟨25, 29, true⟩, ⟨26, 32, true⟩, ⟨27, 29, true⟩, ⟨29, 23, false⟩, ⟨23, 30, true⟩, ⟨30, 6, false⟩, ⟨31, 7, false⟩, ⟨32, 8, false⟩, ⟨36, 39, true⟩, ⟨40, 41, true⟩, ⟨48, 49, true⟩, ⟨51, 52, true⟩, ⟨44, 45, true⟩, ⟨45, 0, false⟩, ⟨49, 7, false⟩, ⟨52, 10, false⟩, ⟨59, 60, true⟩, ⟨62, 63, true⟩, ⟨55, 56, true⟩, ⟨56, 0, false⟩, ⟨60, 7, false⟩, ⟨63, 10, false⟩, ⟨69, 72, true⟩, ⟨2, 8, true⟩, ⟨8, 6, false⟩, ⟨39, 37, false⟩, ⟨37, 38, true⟩, ⟨33, 34, true⟩, ⟨34, 0, false⟩, ⟨38, 7, false⟩, ⟨7, 71, true⟩, ⟨6, 70, true⟩, ⟨41, 10, false⟩, ⟨10, 74, true⟩, ⟨0, 67, true⟩, ⟨9, 73, true⟩, ⟨67, 66, false⟩, ⟨70, 66, false⟩, ⟨71, 66, false⟩, ⟨72, 66, false⟩, ⟨66, 73, true⟩, ⟨73, 74, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source017

namespace Source019

def rows : Rows := [8184, 8104, 8176, 7808, 768, 7168, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[1060, 273, 532, 529, 2082, 2058, 2084, 132, 276, 4130, 1058, 4106, 65], [⟨13, 14, true⟩, ⟨14, 0, false⟩, ⟨16, 19, true⟩, ⟨19, 2, false⟩, ⟨24, 28, true⟩, ⟨26, 29, true⟩, ⟨23, 27, true⟩, ⟨27, 6, false⟩, ⟨28, 7, false⟩, ⟨7, 38, true⟩, ⟨0, 31, true⟩, ⟨29, 8, false⟩, ⟨8, 39, true⟩, ⟨6, 37, true⟩, ⟨31, 38, true⟩, ⟨33, 39, true⟩, ⟨30, 37, true⟩, ⟨38, 37, false⟩, ⟨37, 39, true⟩, ⟨39, 2, false⟩, ⟨42, 49, true⟩, ⟨43, 50, true⟩, ⟨40, 47, true⟩, ⟨47, 9, false⟩, ⟨49, 11, false⟩, ⟨50, 12, false⟩, ⟨12, 61, true⟩, ⟨2, 54, true⟩, ⟨54, 61, true⟩, ⟨55, 57, true⟩, ⟨61, 58, false⟩, ⟨58, 60, true⟩, ⟨51, 53, true⟩, ⟨53, 1, false⟩, ⟨57, 5, false⟩, ⟨5, 68, true⟩, ⟨3, 66, true⟩, ⟨60, 11, false⟩, ⟨11, 71, true⟩, ⟨1, 64, true⟩, ⟨9, 69, true⟩, ⟨64, 62, false⟩, ⟨66, 68, true⟩, ⟨68, 62, false⟩, ⟨62, 69, true⟩, ⟨69, 71, true⟩]⟩, ⟨[258, 2057, 4129, 137, 4132, 1034, 68, 522, 521, 2081, 1033, 4105, 138, 1057], [⟨12, 72, true⟩, ⟨13, 15, true⟩, ⟨15, 2, false⟩, ⟨2, 65, true⟩, ⟨17, 21, true⟩, ⟨18, 22, true⟩, ⟨16, 20, true⟩, ⟨20, 3, false⟩, ⟨21, 4, false⟩, ⟨22, 5, false⟩, ⟨23, 25, true⟩, ⟨25, 1, false⟩, ⟨31, 35, true⟩, ⟨32, 36, true⟩, ⟨30, 34, true⟩, ⟨34, 3, false⟩, ⟨35, 4, false⟩, ⟨36, 5, false⟩, ⟨5, 46, true⟩, ⟨1, 42, true⟩, ⟨42, 46, true⟩, ⟨46, 44, false⟩, ⟨44, 45, true⟩, ⟨47, 48, true⟩, ⟨40, 41, true⟩, ⟨41, 0, false⟩, ⟨45, 4, false⟩, ⟨48, 10, false⟩, ⟨55, 56, true⟩, ⟨58, 59, true⟩, ⟨51, 52, true⟩, ⟨52, 0, false⟩, ⟨56, 4, false⟩, ⟨4, 67, true⟩, ⟨3, 66, true⟩, ⟨59, 10, false⟩, ⟨10, 70, true⟩, ⟨0, 63, true⟩, ⟨9, 69, true⟩, ⟨63, 62, false⟩, ⟨65, 72, true⟩, ⟨66, 67, true⟩, ⟨67, 62, false⟩, ⟨62, 69, true⟩, ⟨70, 69, false⟩, ⟨69, 72, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source019

end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources
