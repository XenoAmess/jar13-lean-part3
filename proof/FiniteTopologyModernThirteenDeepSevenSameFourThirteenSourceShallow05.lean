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

namespace Source028

def rows : Rows := [8184, 8168, 8112, 7680, 4480, 7680, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[2082, 273, 1058, 276, 4106, 145, 4116, 4113, 1034, 2058, 4105, 4130, 148, 65], [⟨4, 68, true⟩, ⟨13, 14, true⟩, ⟨14, 0, false⟩, ⟨17, 21, true⟩, ⟨19, 22, true⟩, ⟨16, 20, true⟩, ⟨20, 6, false⟩, ⟨21, 7, false⟩, ⟨22, 8, false⟩, ⟨24, 28, true⟩, ⟨26, 29, true⟩, ⟨23, 27, true⟩, ⟨27, 6, false⟩, ⟨28, 7, false⟩, ⟨7, 71, true⟩, ⟨0, 64, true⟩, ⟨29, 8, false⟩, ⟨8, 72, true⟩, ⟨2, 66, true⟩, ⟨6, 70, true⟩, ⟨45, 47, true⟩, ⟨48, 50, true⟩, ⟨41, 43, true⟩, ⟨43, 1, false⟩, ⟨47, 5, false⟩, ⟨50, 11, false⟩, ⟨56, 58, true⟩, ⟨59, 61, true⟩, ⟨52, 54, true⟩, ⟨54, 1, false⟩, ⟨58, 5, false⟩, ⟨5, 69, true⟩, ⟨3, 67, true⟩, ⟨61, 11, false⟩, ⟨11, 75, true⟩, ⟨1, 65, true⟩, ⟨9, 73, true⟩, ⟨64, 63, false⟩, ⟨65, 63, false⟩, ⟨66, 72, true⟩, ⟨67, 63, false⟩, ⟨68, 63, false⟩, ⟨69, 63, false⟩, ⟨70, 63, false⟩, ⟨71, 63, false⟩, ⟨72, 63, false⟩, ⟨63, 73, true⟩, ⟨73, 75, true⟩]⟩, ⟨[1060, 2081, 545, 546, 1057, 2057, 548, 4129, 521, 1033, 2084, 522, 4132, 130, 66, 258], [⟨5, 36, true⟩, ⟨11, 39, true⟩, ⟨13, 15, true⟩, ⟨15, 1, false⟩, ⟨16, 18, true⟩, ⟨18, 1, false⟩, ⟨23, 25, true⟩, ⟨25, 1, false⟩, ⟨1, 32, true⟩, ⟨32, 30, false⟩, ⟨33, 40, true⟩, ⟨36, 34, false⟩, ⟨34, 35, true⟩, ⟨39, 37, false⟩, ⟨44, 51, true⟩, ⟨45, 46, true⟩, ⟨55, 62, true⟩, ⟨56, 57, true⟩, ⟨3, 4, true⟩, ⟨4, 0, false⟩, ⟨35, 31, false⟩, ⟨31, 38, true⟩, ⟨30, 37, true⟩, ⟨37, 9, false⟩, ⟨38, 10, false⟩, ⟨40, 12, false⟩, ⟨46, 42, false⟩, ⟨42, 49, true⟩, ⟨41, 48, true⟩, ⟨48, 9, false⟩, ⟨49, 10, false⟩, ⟨51, 12, false⟩, ⟨57, 53, false⟩, ⟨53, 60, true⟩, ⟨52, 59, true⟩, ⟨59, 9, false⟩, ⟨60, 10, false⟩, ⟨10, 74, true⟩, ⟨0, 64, true⟩, ⟨62, 12, false⟩, ⟨12, 76, true⟩, ⟨2, 66, true⟩, ⟨9, 73, true⟩, ⟨64, 74, true⟩, ⟨66, 76, true⟩, ⟨63, 73, true⟩, ⟨74, 73, false⟩, ⟨73, 76, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source028

namespace Source029

def rows : Rows := [8184, 8168, 8176, 4544, 7680, 7680, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[4129, 2065, 4105, 138, 545, 2068, 266, 73, 1041, 2081, 1057, 4113, 4106, 4130, 74, 1044, 137, 529], [⟨11, 79, true⟩, ⟨14, 18, true⟩, ⟨15, 19, true⟩, ⟨13, 17, true⟩, ⟨17, 3, false⟩, ⟨18, 4, false⟩, ⟨19, 5, false⟩, ⟨21, 25, true⟩, ⟨22, 26, true⟩, ⟨20, 24, true⟩, ⟨24, 3, false⟩, ⟨25, 4, false⟩, ⟨4, 72, true⟩, ⟨26, 5, false⟩, ⟨29, 33, true⟩, ⟨27, 31, true⟩, ⟨31, 33, true⟩, ⟨33, 5, false⟩, ⟨5, 73, true⟩, ⟨1, 69, true⟩, ⟨3, 71, true⟩, ⟨38, 39, true⟩, ⟨41, 42, true⟩, ⟨34, 35, true⟩, ⟨35, 0, false⟩, ⟨39, 7, false⟩, ⟨42, 10, false⟩, ⟨48, 51, true⟩, ⟨52, 53, true⟩, ⟨59, 62, true⟩, ⟨2, 8, true⟩, ⟨8, 6, false⟩, ⟨51, 49, false⟩, ⟨49, 50, true⟩, ⟨45, 46, true⟩, ⟨46, 0, false⟩, ⟨50, 7, false⟩, ⟨53, 10, false⟩, ⟨62, 60, false⟩, ⟨60, 61, true⟩, ⟨63, 64, true⟩, ⟨56, 57, true⟩, ⟨57, 0, false⟩, ⟨61, 7, false⟩, ⟨7, 75, true⟩, ⟨6, 74, true⟩, ⟨64, 10, false⟩, ⟨10, 78, true⟩, ⟨0, 68, true⟩, ⟨9, 77, true⟩, ⟨68, 67, false⟩, ⟨69, 67, false⟩, ⟨71, 67, false⟩, ⟨72, 67, false⟩, ⟨73, 67, false⟩, ⟨74, 75, true⟩, ⟨75, 67, false⟩, ⟨67, 77, true⟩, ⟨78, 77, false⟩, ⟨77, 79, true⟩]⟩, ⟨[68, 4116, 2084, 260, 2082, 546, 265, 548, 1060, 1058, 532, 4132, 132], [⟨4, 32, true⟩, ⟨0, 28, true⟩, ⟨3, 31, true⟩, ⟨13, 16, true⟩, ⟨16, 2, false⟩, ⟨20, 23, true⟩, ⟨23, 2, false⟩, ⟨28, 32, true⟩, ⟨31, 32, true⟩, ⟨32, 27, false⟩, ⟨27, 30, true⟩, ⟨30, 2, false⟩, ⟨36, 43, true⟩, ⟨38, 40, true⟩, ⟨47, 54, true⟩, ⟨48, 55, true⟩, ⟨45, 52, true⟩, ⟨52, 9, false⟩, ⟨54, 11, false⟩, ⟨55, 12, false⟩, ⟨58, 65, true⟩, ⟨1, 11, true⟩, ⟨11, 9, false⟩, ⟨43, 41, false⟩, ⟨41, 44, true⟩, ⟨34, 37, true⟩, ⟨37, 2, false⟩, ⟨40, 8, false⟩, ⟨8, 76, true⟩, ⟨6, 74, true⟩, ⟨44, 12, false⟩, ⟨59, 66, true⟩, ⟨56, 63, true⟩, ⟨63, 9, false⟩, ⟨65, 9, false⟩, ⟨66, 12, false⟩, ⟨12, 80, true⟩, ⟨2, 70, true⟩, ⟨9, 77, true⟩, ⟨70, 67, false⟩, ⟨74, 76, true⟩, ⟨76, 67, false⟩, ⟨67, 77, true⟩, ⟨77, 80, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source029

namespace Source032

def rows : Rows := [8184, 8168, 8176, 4160, 8064, 8064, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[148, 2065, 74, 1044, 532, 1041, 4129, 273, 4105, 289, 4113, 529, 545, 2068, 145, 4116, 73], [⟨5, 19, true⟩, ⟨1, 15, true⟩, ⟨14, 18, true⟩, ⟨15, 19, true⟩, ⟨13, 17, true⟩, ⟨17, 3, false⟩, ⟨18, 4, false⟩, ⟨4, 80, true⟩, ⟨19, 3, false⟩, ⟨3, 79, true⟩, ⟨21, 25, true⟩, ⟨23, 26, true⟩, ⟨20, 24, true⟩, ⟨24, 6, false⟩, ⟨25, 7, false⟩, ⟨26, 8, false⟩, ⟨35, 36, true⟩, ⟨38, 39, true⟩, ⟨31, 32, true⟩, ⟨32, 0, false⟩, ⟨36, 7, false⟩, ⟨39, 10, false⟩, ⟨45, 48, true⟩, ⟨49, 50, true⟩, ⟨54, 58, true⟩, ⟨56, 59, true⟩, ⟨53, 57, true⟩, ⟨57, 6, false⟩, ⟨58, 7, false⟩, ⟨59, 8, false⟩, ⟨65, 69, true⟩, ⟨67, 70, true⟩, ⟨64, 68, true⟩, ⟨68, 6, false⟩, ⟨69, 7, false⟩, ⟨70, 8, false⟩, ⟨78, 84, true⟩, ⟨2, 8, true⟩, ⟨8, 6, false⟩, ⟨48, 46, false⟩, ⟨46, 47, true⟩, ⟨42, 43, true⟩, ⟨43, 0, false⟩, ⟨47, 7, false⟩, ⟨7, 83, true⟩, ⟨6, 82, true⟩, ⟨50, 10, false⟩, ⟨10, 86, true⟩, ⟨0, 76, true⟩, ⟨9, 85, true⟩, ⟨76, 75, false⟩, ⟨79, 80, true⟩, ⟨80, 75, false⟩, ⟨82, 75, false⟩, ⟨83, 75, false⟩, ⟨84, 75, false⟩, ⟨75, 85, true⟩, ⟨85, 86, true⟩]⟩, ⟨[548, 4130, 2081, 2082, 292, 1057, 1058, 2084, 4132, 4106, 162, 290, 161, 546, 276, 1060, 164, 68], [⟨5, 81, true⟩, ⟨3, 79, true⟩, ⟨8, 37, true⟩, ⟨6, 35, true⟩, ⟨13, 16, true⟩, ⟨16, 2, false⟩, ⟨21, 28, true⟩, ⟨22, 29, true⟩, ⟨23, 30, true⟩, ⟨20, 27, true⟩, ⟨27, 9, false⟩, ⟨28, 10, false⟩, ⟨29, 11, false⟩, ⟨30, 12, false⟩, ⟨33, 40, true⟩, ⟨35, 37, true⟩, ⟨37, 34, false⟩, ⟨34, 41, true⟩, ⟨31, 38, true⟩, ⟨38, 9, false⟩, ⟨40, 11, false⟩, ⟨41, 12, false⟩, ⟨44, 51, true⟩, ⟨45, 52, true⟩, ⟨42, 49, true⟩, ⟨49, 9, false⟩, ⟨51, 11, false⟩, ⟨52, 12, false⟩, ⟨54, 61, true⟩, ⟨55, 62, true⟩, ⟨56, 63, true⟩, ⟨53, 60, true⟩, ⟨60, 9, false⟩, ⟨61, 10, false⟩, ⟨10, 72, true⟩, ⟨0, 65, true⟩, ⟨62, 11, false⟩, ⟨63, 12, false⟩, ⟨65, 72, true⟩, ⟨66, 73, true⟩, ⟨67, 74, true⟩, ⟨64, 71, true⟩, ⟨71, 9, false⟩, ⟨72, 9, false⟩, ⟨73, 11, false⟩, ⟨11, 87, true⟩, ⟨1, 77, true⟩, ⟨74, 12, false⟩, ⟨12, 88, true⟩, ⟨2, 78, true⟩, ⟨9, 85, true⟩, ⟨77, 75, false⟩, ⟨78, 88, true⟩, ⟨79, 81, true⟩, ⟨81, 75, false⟩, ⟨75, 85, true⟩, ⟨87, 85, false⟩, ⟨85, 88, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source032

end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources
