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

namespace Source025

def rows : Rows := [8184, 8168, 8176, 320, 8064, 7680, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[2065, 529, 1041, 2084, 145, 273, 2068, 148, 74, 4113, 532, 73, 265, 276], [⟨5, 19, true⟩, ⟨1, 15, true⟩, ⟨12, 69, true⟩, ⟨9, 66, true⟩, ⟨14, 18, true⟩, ⟨15, 19, true⟩, ⟨13, 17, true⟩, ⟨17, 3, false⟩, ⟨18, 4, false⟩, ⟨4, 32, true⟩, ⟨19, 3, false⟩, ⟨3, 31, true⟩, ⟨21, 25, true⟩, ⟨23, 26, true⟩, ⟨20, 24, true⟩, ⟨24, 6, false⟩, ⟨25, 7, false⟩, ⟨26, 8, false⟩, ⟨30, 36, true⟩, ⟨31, 32, true⟩, ⟨32, 28, false⟩, ⟨28, 35, true⟩, ⟨27, 34, true⟩, ⟨34, 6, false⟩, ⟨35, 7, false⟩, ⟨36, 8, false⟩, ⟨38, 42, true⟩, ⟨40, 43, true⟩, ⟨37, 41, true⟩, ⟨41, 6, false⟩, ⟨42, 7, false⟩, ⟨43, 8, false⟩, ⟨8, 65, true⟩, ⟨2, 62, true⟩, ⟨49, 53, true⟩, ⟨48, 52, true⟩, ⟨52, 53, true⟩, ⟨53, 7, false⟩, ⟨60, 64, true⟩, ⟨62, 59, false⟩, ⟨65, 63, false⟩, ⟨63, 64, true⟩, ⟨66, 69, true⟩, ⟨69, 59, false⟩, ⟨59, 64, true⟩, ⟨64, 7, false⟩, ⟨7, 75, true⟩, ⟨0, 71, true⟩, ⟨6, 74, true⟩, ⟨71, 75, true⟩, ⟨70, 74, true⟩, ⟨74, 75, true⟩]⟩, ⟨[2082, 546, 1060, 2081, 266, 1058, 4116, 1057, 548, 545, 1044, 4132, 4129, 4130, 130, 68], [⟨5, 33, true⟩, ⟨3, 31, true⟩, ⟨13, 16, true⟩, ⟨16, 2, false⟩, ⟨20, 22, true⟩, ⟨22, 1, false⟩, ⟨29, 33, true⟩, ⟨27, 31, true⟩, ⟨31, 33, true⟩, ⟨33, 1, false⟩, ⟨38, 45, true⟩, ⟨39, 46, true⟩, ⟨40, 47, true⟩, ⟨37, 44, true⟩, ⟨44, 9, false⟩, ⟨45, 10, false⟩, ⟨46, 11, false⟩, ⟨47, 12, false⟩, ⟨49, 56, true⟩, ⟨50, 57, true⟩, ⟨52, 54, true⟩, ⟨60, 67, true⟩, ⟨61, 68, true⟩, ⟨59, 66, true⟩, ⟨66, 9, false⟩, ⟨67, 10, false⟩, ⟨68, 11, false⟩, ⟨71, 78, true⟩, ⟨0, 10, true⟩, ⟨10, 9, false⟩, ⟨56, 55, false⟩, ⟨72, 79, true⟩, ⟨1, 11, true⟩, ⟨11, 9, false⟩, ⟨57, 55, false⟩, ⟨55, 58, true⟩, ⟨48, 51, true⟩, ⟨51, 2, false⟩, ⟨54, 8, false⟩, ⟨8, 76, true⟩, ⟨6, 74, true⟩, ⟨58, 12, false⟩, ⟨12, 80, true⟩, ⟨2, 73, true⟩, ⟨9, 77, true⟩, ⟨73, 70, false⟩, ⟨74, 76, true⟩, ⟨76, 70, false⟩, ⟨70, 77, true⟩, ⟨78, 77, false⟩, ⟨79, 77, false⟩, ⟨77, 80, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source025

namespace Source026

def rows : Rows := [8184, 8168, 8176, 192, 8064, 7936, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[1057, 4113, 276, 73, 2065, 4129, 145, 137, 529, 74, 273, 1041, 148], [⟨5, 19, true⟩, ⟨1, 15, true⟩, ⟨14, 18, true⟩, ⟨15, 19, true⟩, ⟨13, 17, true⟩, ⟨17, 3, false⟩, ⟨18, 4, false⟩, ⟨4, 25, true⟩, ⟨19, 3, false⟩, ⟨3, 24, true⟩, ⟨23, 29, true⟩, ⟨24, 25, true⟩, ⟨25, 21, false⟩, ⟨21, 28, true⟩, ⟨20, 27, true⟩, ⟨27, 6, false⟩, ⟨28, 7, false⟩, ⟨29, 8, false⟩, ⟨8, 36, true⟩, ⟨2, 33, true⟩, ⟨31, 35, true⟩, ⟨33, 36, true⟩, ⟨30, 34, true⟩, ⟨34, 6, false⟩, ⟨35, 7, false⟩, ⟨36, 6, false⟩, ⟨42, 46, true⟩, ⟨41, 45, true⟩, ⟨45, 46, true⟩, ⟨46, 7, false⟩, ⟨56, 57, true⟩, ⟨59, 60, true⟩, ⟨52, 53, true⟩, ⟨53, 0, false⟩, ⟨57, 7, false⟩, ⟨60, 10, false⟩, ⟨10, 82, true⟩, ⟨9, 81, true⟩, ⟨64, 68, true⟩, ⟨63, 67, true⟩, ⟨67, 68, true⟩, ⟨68, 7, false⟩, ⟨7, 79, true⟩, ⟨0, 75, true⟩, ⟨6, 78, true⟩, ⟨75, 74, false⟩, ⟨78, 79, true⟩, ⟨79, 74, false⟩, ⟨74, 81, true⟩, ⟨81, 82, true⟩]⟩, ⟨[548, 1044, 1060, 2082, 545, 138, 68, 289, 532, 2084, 290, 2081, 546, 4116, 4132, 2068, 292, 1058, 4130], [⟨5, 26, true⟩, ⟨3, 24, true⟩, ⟨13, 16, true⟩, ⟨16, 2, false⟩, ⟨22, 26, true⟩, ⟨20, 24, true⟩, ⟨24, 26, true⟩, ⟨26, 1, false⟩, ⟨31, 38, true⟩, ⟨32, 39, true⟩, ⟨33, 40, true⟩, ⟨30, 37, true⟩, ⟨37, 9, false⟩, ⟨38, 10, false⟩, ⟨39, 11, false⟩, ⟨40, 12, false⟩, ⟨42, 49, true⟩, ⟨43, 50, true⟩, ⟨45, 47, true⟩, ⟨54, 61, true⟩, ⟨56, 58, true⟩, ⟨64, 71, true⟩, ⟨0, 10, true⟩, ⟨10, 9, false⟩, ⟨49, 48, false⟩, ⟨65, 72, true⟩, ⟨67, 69, true⟩, ⟨71, 70, false⟩, ⟨76, 83, true⟩, ⟨1, 11, true⟩, ⟨11, 9, false⟩, ⟨50, 48, false⟩, ⟨48, 51, true⟩, ⟨41, 44, true⟩, ⟨44, 2, false⟩, ⟨47, 8, false⟩, ⟨51, 12, false⟩, ⟨61, 59, false⟩, ⟨59, 62, true⟩, ⟨52, 55, true⟩, ⟨55, 2, false⟩, ⟨58, 8, false⟩, ⟨62, 12, false⟩, ⟨72, 70, false⟩, ⟨70, 73, true⟩, ⟨63, 66, true⟩, ⟨66, 2, false⟩, ⟨69, 8, false⟩, ⟨8, 80, true⟩, ⟨6, 78, true⟩, ⟨73, 12, false⟩, ⟨12, 84, true⟩, ⟨2, 77, true⟩, ⟨9, 81, true⟩, ⟨77, 74, false⟩, ⟨78, 80, true⟩, ⟨80, 74, false⟩, ⟨74, 81, true⟩, ⟨83, 81, false⟩, ⟨81, 84, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source026

namespace Source027

def rows : Rows := [8184, 8168, 7984, 7680, 4352, 7680, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[4132, 546, 2057, 1058, 4116, 2084, 2081, 4129, 548, 4105, 545, 1057, 4113, 1060, 65, 258, 129], [⟨7, 67, true⟩, ⟨8, 68, true⟩, ⟨6, 66, true⟩, ⟨13, 14, true⟩, ⟨14, 0, false⟩, ⟨16, 17, true⟩, ⟨17, 0, false⟩, ⟨19, 21, true⟩, ⟨21, 1, false⟩, ⟨27, 34, true⟩, ⟨28, 35, true⟩, ⟨29, 36, true⟩, ⟨26, 33, true⟩, ⟨33, 9, false⟩, ⟨34, 10, false⟩, ⟨35, 11, false⟩, ⟨11, 46, true⟩, ⟨1, 39, true⟩, ⟨36, 12, false⟩, ⟨38, 45, true⟩, ⟨39, 46, true⟩, ⟨40, 47, true⟩, ⟨37, 44, true⟩, ⟨44, 9, false⟩, ⟨45, 10, false⟩, ⟨46, 9, false⟩, ⟨47, 12, false⟩, ⟨51, 58, true⟩, ⟨52, 53, true⟩, ⟨63, 64, true⟩, ⟨3, 4, true⟩, ⟨4, 0, false⟩, ⟨53, 49, false⟩, ⟨49, 56, true⟩, ⟨48, 55, true⟩, ⟨55, 9, false⟩, ⟨56, 10, false⟩, ⟨10, 70, true⟩, ⟨0, 60, true⟩, ⟨58, 12, false⟩, ⟨12, 72, true⟩, ⟨2, 62, true⟩, ⟨9, 69, true⟩, ⟨60, 59, false⟩, ⟨62, 59, false⟩, ⟨64, 59, false⟩, ⟨66, 59, false⟩, ⟨67, 59, false⟩, ⟨68, 59, false⟩, ⟨59, 69, true⟩, ⟨70, 69, false⟩, ⟨69, 72, true⟩]⟩, ⟨[1033, 2058, 4130, 273, 522, 1034, 2082, 4106, 521, 276, 66, 130], [⟨7, 24, true⟩, ⟨8, 25, true⟩, ⟨2, 22, true⟩, ⟨6, 23, true⟩, ⟨13, 15, true⟩, ⟨15, 1, false⟩, ⟨16, 18, true⟩, ⟨18, 1, false⟩, ⟨20, 24, true⟩, ⟨22, 25, true⟩, ⟨19, 23, true⟩, ⟨25, 23, false⟩, ⟨23, 24, true⟩, ⟨24, 0, false⟩, ⟨27, 31, true⟩, ⟨28, 32, true⟩, ⟨26, 30, true⟩, ⟨30, 3, false⟩, ⟨31, 4, false⟩, ⟨4, 42, true⟩, ⟨0, 38, true⟩, ⟨32, 5, false⟩, ⟨38, 42, true⟩, ⟨39, 43, true⟩, ⟨37, 41, true⟩, ⟨41, 3, false⟩, ⟨42, 3, false⟩, ⟨43, 5, false⟩, ⟨52, 54, true⟩, ⟨55, 57, true⟩, ⟨48, 50, true⟩, ⟨50, 1, false⟩, ⟨54, 5, false⟩, ⟨5, 65, true⟩, ⟨3, 63, true⟩, ⟨57, 11, false⟩, ⟨11, 71, true⟩, ⟨1, 61, true⟩, ⟨9, 69, true⟩, ⟨61, 59, false⟩, ⟨63, 65, true⟩, ⟨65, 59, false⟩, ⟨59, 69, true⟩, ⟨69, 71, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source027

end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources
