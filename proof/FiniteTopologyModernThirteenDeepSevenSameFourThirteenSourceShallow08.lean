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

namespace Source102

def rows : Rows := [8184, 8184, 7984, 7936, 4864, 7168, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[265, 2082, 4113, 2084, 2081, 1058, 1057, 4105, 2057, 273, 1060, 1033, 521, 529, 66, 129], [⟨14, 16, true⟩, ⟨16, 1, false⟩, ⟨17, 18, true⟩, ⟨18, 0, false⟩, ⟨24, 25, true⟩, ⟨27, 28, true⟩, ⟨20, 21, true⟩, ⟨21, 0, false⟩, ⟨25, 4, false⟩, ⟨28, 7, false⟩, ⟨35, 36, true⟩, ⟨38, 39, true⟩, ⟨31, 32, true⟩, ⟨32, 0, false⟩, ⟨36, 4, false⟩, ⟨39, 7, false⟩, ⟨7, 72, true⟩, ⟨6, 71, true⟩, ⟨44, 51, true⟩, ⟨45, 52, true⟩, ⟨46, 47, true⟩, ⟨55, 62, true⟩, ⟨1, 12, true⟩, ⟨12, 10, false⟩, ⟨51, 49, false⟩, ⟨56, 63, true⟩, ⟨2, 13, true⟩, ⟨13, 10, false⟩, ⟨52, 49, false⟩, ⟨49, 50, true⟩, ⟨42, 43, true⟩, ⟨43, 0, false⟩, ⟨47, 4, false⟩, ⟨50, 11, false⟩, ⟨11, 61, true⟩, ⟨10, 60, true⟩, ⟨57, 58, true⟩, ⟨60, 53, false⟩, ⟨61, 54, false⟩, ⟨54, 58, true⟩, ⟨62, 53, false⟩, ⟨63, 53, false⟩, ⟨53, 58, true⟩, ⟨58, 4, false⟩, ⟨4, 69, true⟩, ⟨0, 65, true⟩, ⟨3, 68, true⟩, ⟨65, 64, false⟩, ⟨68, 69, true⟩, ⟨69, 64, false⟩, ⟨64, 71, true⟩, ⟨71, 72, true⟩]⟩, ⟨[4116, 4129, 4132, 4130, 4114, 266, 530, 1034, 532, 274, 276, 2058, 522, 4106, 130, 65], [⟨11, 76, true⟩, ⟨12, 77, true⟩, ⟨13, 78, true⟩, ⟨10, 75, true⟩, ⟨14, 15, true⟩, ⟨15, 0, false⟩, ⟨0, 65, true⟩, ⟨17, 19, true⟩, ⟨19, 1, false⟩, ⟨23, 30, true⟩, ⟨24, 26, true⟩, ⟨34, 41, true⟩, ⟨35, 37, true⟩, ⟨44, 48, true⟩, ⟨42, 46, true⟩, ⟨46, 48, true⟩, ⟨48, 5, false⟩, ⟨55, 59, true⟩, ⟨53, 57, true⟩, ⟨57, 59, true⟩, ⟨59, 5, false⟩, ⟨65, 76, true⟩, ⟨68, 70, true⟩, ⟨3, 5, true⟩, ⟨5, 1, false⟩, ⟨26, 22, false⟩, ⟨22, 29, true⟩, ⟨20, 27, true⟩, ⟨27, 6, false⟩, ⟨29, 8, false⟩, ⟨30, 9, false⟩, ⟨37, 33, false⟩, ⟨33, 40, true⟩, ⟨31, 38, true⟩, ⟨38, 6, false⟩, ⟨40, 8, false⟩, ⟨8, 73, true⟩, ⟨1, 66, true⟩, ⟨41, 9, false⟩, ⟨9, 74, true⟩, ⟨2, 67, true⟩, ⟨6, 71, true⟩, ⟨66, 64, false⟩, ⟨67, 64, false⟩, ⟨70, 64, false⟩, ⟨71, 64, false⟩, ⟨73, 64, false⟩, ⟨74, 64, false⟩, ⟨64, 75, true⟩, ⟨76, 75, false⟩, ⟨77, 75, false⟩, ⟨75, 78, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source102

namespace Source104

def rows : Rows := [8184, 8184, 8112, 8064, 4480, 7680, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[146, 1034, 2058, 1033, 274, 521, 522, 4130, 266, 2082, 1058, 4114, 4106, 148, 4116, 276, 546, 138], [⟨20, 27, true⟩, ⟨21, 23, true⟩, ⟨31, 38, true⟩, ⟨32, 34, true⟩, ⟨40, 44, true⟩, ⟨46, 48, true⟩, ⟨51, 55, true⟩, ⟨0, 4, true⟩, ⟨4, 3, false⟩, ⟨44, 43, false⟩, ⟨43, 45, true⟩, ⟨39, 41, true⟩, ⟨41, 1, false⟩, ⟨45, 5, false⟩, ⟨48, 12, false⟩, ⟨55, 54, false⟩, ⟨54, 56, true⟩, ⟨57, 59, true⟩, ⟨50, 52, true⟩, ⟨52, 1, false⟩, ⟨56, 5, false⟩, ⟨59, 12, false⟩, ⟨65, 67, true⟩, ⟨68, 70, true⟩, ⟨61, 63, true⟩, ⟨63, 1, false⟩, ⟨67, 5, false⟩, ⟨70, 12, false⟩, ⟨12, 85, true⟩, ⟨10, 83, true⟩, ⟨75, 82, true⟩, ⟨2, 9, true⟩, ⟨9, 6, false⟩, ⟨27, 24, false⟩, ⟨24, 26, true⟩, ⟨17, 19, true⟩, ⟨19, 1, false⟩, ⟨23, 5, false⟩, ⟨26, 8, false⟩, ⟨38, 35, false⟩, ⟨35, 37, true⟩, ⟨28, 30, true⟩, ⟨30, 1, false⟩, ⟨34, 5, false⟩, ⟨5, 78, true⟩, ⟨3, 76, true⟩, ⟨37, 8, false⟩, ⟨8, 81, true⟩, ⟨1, 74, true⟩, ⟨6, 79, true⟩, ⟨74, 72, false⟩, ⟨76, 78, true⟩, ⟨78, 72, false⟩, ⟨79, 72, false⟩, ⟨81, 72, false⟩, ⟨82, 72, false⟩, ⟨72, 83, true⟩, ⟨83, 85, true⟩]⟩, ⟨[145, 545, 65, 2081, 66, 1060, 2057, 137, 265, 4113, 1057, 273, 4105, 4129, 548, 4132, 2084], [⟨1, 16, true⟩, ⟨16, 14, false⟩, ⟨14, 15, true⟩, ⟨15, 0, false⟩, ⟨21, 22, true⟩, ⟨24, 25, true⟩, ⟨17, 18, true⟩, ⟨18, 0, false⟩, ⟨22, 4, false⟩, ⟨25, 7, false⟩, ⟨32, 33, true⟩, ⟨35, 36, true⟩, ⟨28, 29, true⟩, ⟨29, 0, false⟩, ⟨33, 4, false⟩, ⟨36, 7, false⟩, ⟨7, 80, true⟩, ⟨6, 79, true⟩, ⟨40, 47, true⟩, ⟨42, 49, true⟩, ⟨39, 46, true⟩, ⟨46, 10, false⟩, ⟨47, 11, false⟩, ⟨49, 13, false⟩, ⟨51, 58, true⟩, ⟨53, 60, true⟩, ⟨50, 57, true⟩, ⟨57, 10, false⟩, ⟨58, 11, false⟩, ⟨60, 13, false⟩, ⟨64, 71, true⟩, ⟨65, 66, true⟩, ⟨75, 86, true⟩, ⟨2, 13, true⟩, ⟨13, 10, false⟩, ⟨71, 68, false⟩, ⟨68, 69, true⟩, ⟨61, 62, true⟩, ⟨62, 0, false⟩, ⟨66, 4, false⟩, ⟨4, 77, true⟩, ⟨3, 76, true⟩, ⟨69, 11, false⟩, ⟨11, 84, true⟩, ⟨0, 73, true⟩, ⟨10, 83, true⟩, ⟨73, 72, false⟩, ⟨76, 77, true⟩, ⟨77, 72, false⟩, ⟨79, 80, true⟩, ⟨80, 72, false⟩, ⟨72, 83, true⟩, ⟨84, 83, false⟩, ⟨83, 86, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source104

namespace Source105

def rows : Rows := [8184, 8184, 8176, 8128, 4160, 8064, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[546, 1034, 2057, 4130, 137, 4114, 4106, 138, 4132, 1058, 4105, 82, 4116, 266, 1060, 84, 2058, 74, 522], [⟨17, 24, true⟩, ⟨18, 20, true⟩, ⟨26, 30, true⟩, ⟨27, 31, true⟩, ⟨25, 29, true⟩, ⟨29, 3, false⟩, ⟨30, 4, false⟩, ⟨31, 5, false⟩, ⟨38, 42, true⟩, ⟨36, 40, true⟩, ⟨40, 42, true⟩, ⟨42, 5, false⟩, ⟨51, 53, true⟩, ⟨54, 56, true⟩, ⟨47, 49, true⟩, ⟨49, 1, false⟩, ⟨53, 5, false⟩, ⟨56, 12, false⟩, ⟨61, 68, true⟩, ⟨62, 64, true⟩, ⟨70, 74, true⟩, ⟨71, 75, true⟩, ⟨69, 73, true⟩, ⟨73, 3, false⟩, ⟨74, 4, false⟩, ⟨4, 85, true⟩, ⟨0, 81, true⟩, ⟨75, 5, false⟩, ⟨81, 85, true⟩, ⟨85, 84, false⟩, ⟨84, 86, true⟩, ⟨3, 5, true⟩, ⟨5, 1, false⟩, ⟨20, 16, false⟩, ⟨16, 23, true⟩, ⟨14, 21, true⟩, ⟨21, 6, false⟩, ⟨23, 8, false⟩, ⟨8, 89, true⟩, ⟨24, 9, false⟩, ⟨9, 90, true⟩, ⟨6, 87, true⟩, ⟨64, 60, false⟩, ⟨60, 67, true⟩, ⟨58, 65, true⟩, ⟨65, 10, false⟩, ⟨67, 12, false⟩, ⟨12, 93, true⟩, ⟨1, 82, true⟩, ⟨68, 13, false⟩, ⟨13, 94, true⟩, ⟨2, 83, true⟩, ⟨10, 91, true⟩, ⟨82, 80, false⟩, ⟨83, 80, false⟩, ⟨86, 80, false⟩, ⟨87, 80, false⟩, ⟨89, 80, false⟩, ⟨90, 80, false⟩, ⟨80, 91, true⟩, ⟨93, 91, false⟩, ⟨91, 94, true⟩]⟩, ⟨[73, 1033, 164, 162, 290, 521, 289, 545, 4129, 4113, 2082, 292, 265, 81, 1057, 161, 2084, 2081, 548], [⟨18, 19, true⟩, ⟨21, 22, true⟩, ⟨14, 15, true⟩, ⟨15, 0, false⟩, ⟨19, 4, false⟩, ⟨22, 7, false⟩, ⟨7, 88, true⟩, ⟨6, 87, true⟩, ⟨26, 33, true⟩, ⟨27, 34, true⟩, ⟨28, 35, true⟩, ⟨25, 32, true⟩, ⟨32, 10, false⟩, ⟨33, 11, false⟩, ⟨34, 12, false⟩, ⟨35, 13, false⟩, ⟨38, 45, true⟩, ⟨39, 46, true⟩, ⟨40, 41, true⟩, ⟨50, 57, true⟩, ⟨51, 52, true⟩, ⟨62, 63, true⟩, ⟨3, 4, true⟩, ⟨4, 0, false⟩, ⟨41, 37, false⟩, ⟨37, 44, true⟩, ⟨36, 43, true⟩, ⟨43, 10, false⟩, ⟨44, 11, false⟩, ⟨45, 12, false⟩, ⟨12, 78, true⟩, ⟨1, 71, true⟩, ⟨46, 13, false⟩, ⟨52, 48, false⟩, ⟨48, 55, true⟩, ⟨47, 54, true⟩, ⟨54, 10, false⟩, ⟨55, 11, false⟩, ⟨57, 13, false⟩, ⟨13, 79, true⟩, ⟨2, 72, true⟩, ⟨63, 59, false⟩, ⟨59, 66, true⟩, ⟨58, 65, true⟩, ⟨65, 66, true⟩, ⟨66, 11, false⟩, ⟨70, 77, true⟩, ⟨71, 78, true⟩, ⟨72, 79, true⟩, ⟨69, 76, true⟩, ⟨76, 10, false⟩, ⟨77, 11, false⟩, ⟨11, 92, true⟩, ⟨0, 81, true⟩, ⟨78, 10, false⟩, ⟨79, 10, false⟩, ⟨10, 91, true⟩, ⟨81, 80, false⟩, ⟨87, 88, true⟩, ⟨88, 80, false⟩, ⟨80, 91, true⟩, ⟨91, 92, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source105

end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources
