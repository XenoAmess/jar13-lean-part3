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

namespace Source107

def rows : Rows := [8184, 8184, 8176, 8128, 4544, 7680, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[2081, 4130, 4129, 1034, 146, 4132, 138, 4114, 2082, 4116, 274, 4106, 1058, 82, 84, 266, 148, 548, 4113, 1060, 2084], [⟨7, 88, true⟩, ⟨16, 23, true⟩, ⟨17, 24, true⟩, ⟨14, 21, true⟩, ⟨21, 6, false⟩, ⟨23, 8, false⟩, ⟨24, 9, false⟩, ⟨28, 35, true⟩, ⟨29, 31, true⟩, ⟨40, 42, true⟩, ⟨43, 45, true⟩, ⟨36, 38, true⟩, ⟨38, 1, false⟩, ⟨42, 5, false⟩, ⟨45, 8, false⟩, ⟨50, 57, true⟩, ⟨47, 54, true⟩, ⟨54, 57, true⟩, ⟨57, 13, false⟩, ⟨61, 68, true⟩, ⟨62, 64, true⟩, ⟨70, 77, true⟩, ⟨71, 78, true⟩, ⟨72, 79, true⟩, ⟨69, 76, true⟩, ⟨76, 10, false⟩, ⟨77, 11, false⟩, ⟨11, 92, true⟩, ⟨0, 81, true⟩, ⟨78, 12, false⟩, ⟨79, 13, false⟩, ⟨81, 80, false⟩, ⟨84, 86, true⟩, ⟨3, 5, true⟩, ⟨5, 1, false⟩, ⟨31, 27, false⟩, ⟨27, 34, true⟩, ⟨25, 32, true⟩, ⟨32, 6, false⟩, ⟨34, 8, false⟩, ⟨8, 89, true⟩, ⟨35, 9, false⟩, ⟨9, 90, true⟩, ⟨6, 87, true⟩, ⟨64, 60, false⟩, ⟨60, 67, true⟩, ⟨58, 65, true⟩, ⟨65, 10, false⟩, ⟨67, 12, false⟩, ⟨12, 93, true⟩, ⟨1, 82, true⟩, ⟨68, 13, false⟩, ⟨13, 94, true⟩, ⟨2, 83, true⟩, ⟨10, 91, true⟩, ⟨82, 80, false⟩, ⟨83, 80, false⟩, ⟨86, 80, false⟩, ⟨87, 80, false⟩, ⟨88, 80, false⟩, ⟨89, 80, false⟩, ⟨90, 80, false⟩, ⟨80, 91, true⟩, ⟨92, 91, false⟩, ⟨93, 91, false⟩, ⟨91, 94, true⟩]⟩, ⟨[521, 265, 545, 4105, 273, 74, 522, 2057, 1033, 276, 137, 73, 81, 2058, 546, 1057, 145], [⟨9, 46, true⟩, ⟨2, 39, true⟩, ⟨12, 56, true⟩, ⟨16, 20, true⟩, ⟨21, 22, true⟩, ⟨29, 30, true⟩, ⟨32, 33, true⟩, ⟨25, 26, true⟩, ⟨26, 0, false⟩, ⟨30, 4, false⟩, ⟨33, 7, false⟩, ⟨39, 46, true⟩, ⟨40, 41, true⟩, ⟨46, 43, false⟩, ⟨43, 44, true⟩, ⟨6, 7, true⟩, ⟨7, 0, false⟩, ⟨22, 15, false⟩, ⟨15, 19, true⟩, ⟨14, 18, true⟩, ⟨18, 3, false⟩, ⟨19, 4, false⟩, ⟨20, 5, false⟩, ⟨36, 37, true⟩, ⟨37, 0, false⟩, ⟨41, 4, false⟩, ⟨44, 0, false⟩, ⟨62, 63, true⟩, ⟨65, 66, true⟩, ⟨58, 59, true⟩, ⟨59, 0, false⟩, ⟨63, 4, false⟩, ⟨66, 11, false⟩, ⟨11, 55, true⟩, ⟨10, 54, true⟩, ⟨54, 47, false⟩, ⟨55, 48, false⟩, ⟨48, 52, true⟩, ⟨56, 49, false⟩, ⟨49, 53, true⟩, ⟨47, 51, true⟩, ⟨51, 3, false⟩, ⟨52, 4, false⟩, ⟨53, 5, false⟩, ⟨5, 75, true⟩, ⟨1, 71, true⟩, ⟨70, 74, true⟩, ⟨71, 75, true⟩, ⟨69, 73, true⟩, ⟨73, 3, false⟩, ⟨74, 4, false⟩, ⟨4, 85, true⟩, ⟨0, 81, true⟩, ⟨75, 3, false⟩, ⟨3, 84, true⟩, ⟨81, 85, true⟩, ⟨80, 84, true⟩, ⟨84, 85, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source107

end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources
