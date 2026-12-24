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

namespace Source007

def rows : Rows := [8176, 8176, 4544, 7680, 4544, 7680, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[1057, 545, 4104, 2081, 2082, 68, 274, 4100, 4129, 132, 546], [⟨3, 56, true⟩, ⟨6, 30, true⟩, ⟨4, 28, true⟩, ⟨10, 13, true⟩, ⟨13, 2, false⟩, ⟨17, 20, true⟩, ⟨20, 2, false⟩, ⟨2, 55, true⟩, ⟨26, 30, true⟩, ⟨24, 28, true⟩, ⟨28, 30, true⟩, ⟨30, 1, false⟩, ⟨32, 36, true⟩, ⟨33, 37, true⟩, ⟨31, 35, true⟩, ⟨35, 7, false⟩, ⟨36, 8, false⟩, ⟨37, 9, false⟩, ⟨9, 51, true⟩, ⟨1, 47, true⟩, ⟨39, 43, true⟩, ⟨38, 42, true⟩, ⟨42, 43, true⟩, ⟨43, 8, false⟩, ⟨46, 50, true⟩, ⟨47, 51, true⟩, ⟨45, 49, true⟩, ⟨49, 7, false⟩, ⟨50, 8, false⟩, ⟨8, 61, true⟩, ⟨0, 53, true⟩, ⟨51, 7, false⟩, ⟨7, 60, true⟩, ⟨53, 61, true⟩, ⟨55, 52, false⟩, ⟨56, 52, false⟩, ⟨52, 60, true⟩, ⟨60, 61, true⟩]⟩, ⟨[260, 1032, 2056, 1058, 4130, 520, 82, 4114, 4113, 81, 146, 145, 273], [⟨2, 27, true⟩, ⟨11, 15, true⟩, ⟨12, 16, true⟩, ⟨10, 14, true⟩, ⟨14, 4, false⟩, ⟨15, 5, false⟩, ⟨16, 6, false⟩, ⟨18, 22, true⟩, ⟨19, 23, true⟩, ⟨17, 21, true⟩, ⟨21, 4, false⟩, ⟨22, 5, false⟩, ⟨23, 6, false⟩, ⟨6, 59, true⟩, ⟨25, 29, true⟩, ⟨27, 24, false⟩, ⟨24, 28, true⟩, ⟨28, 29, true⟩, ⟨29, 5, false⟩, ⟨5, 58, true⟩, ⟨0, 53, true⟩, ⟨4, 57, true⟩, ⟨31, 34, true⟩, ⟨34, 3, false⟩, ⟨40, 44, true⟩, ⟨42, 44, true⟩, ⟨45, 48, true⟩, ⟨48, 3, false⟩, ⟨3, 41, true⟩, ⟨41, 38, false⟩, ⟨38, 44, true⟩, ⟨44, 9, false⟩, ⟨9, 62, true⟩, ⟨1, 54, true⟩, ⟨7, 60, true⟩, ⟨53, 58, true⟩, ⟨54, 52, false⟩, ⟨57, 52, false⟩, ⟨58, 52, false⟩, ⟨59, 52, false⟩, ⟨52, 60, true⟩, ⟨60, 62, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source007

namespace Source009

def rows : Rows := [7992, 8168, 8176, 768, 7680, 7168, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[1058, 1057, 66, 1041, 1044, 260, 2065, 4130, 4129, 1060, 2081, 130, 2082], [⟨8, 42, true⟩, ⟨12, 46, true⟩, ⟨13, 14, true⟩, ⟨14, 1, false⟩, ⟨16, 17, true⟩, ⟨17, 1, false⟩, ⟨19, 22, true⟩, ⟨22, 2, false⟩, ⟨2, 39, true⟩, ⟨38, 45, true⟩, ⟨39, 36, false⟩, ⟨42, 40, false⟩, ⟨40, 41, true⟩, ⟨46, 43, false⟩, ⟨49, 56, true⟩, ⟨51, 52, true⟩, ⟨6, 7, true⟩, ⟨7, 0, false⟩, ⟨41, 37, false⟩, ⟨37, 44, true⟩, ⟨36, 43, true⟩, ⟨43, 9, false⟩, ⟨44, 10, false⟩, ⟨45, 11, false⟩, ⟨52, 48, false⟩, ⟨48, 55, true⟩, ⟨47, 54, true⟩, ⟨54, 9, false⟩, ⟨55, 10, false⟩, ⟨10, 66, true⟩, ⟨0, 59, true⟩, ⟨56, 11, false⟩, ⟨11, 67, true⟩, ⟨1, 60, true⟩, ⟨9, 65, true⟩, ⟨59, 66, true⟩, ⟨60, 67, true⟩, ⟨58, 65, true⟩, ⟨66, 65, false⟩, ⟨65, 67, true⟩]⟩, ⟨[529, 521, 2068, 4116, 132, 532, 265, 522, 2084, 4132, 4113, 266, 68], [⟨13, 15, true⟩, ⟨15, 2, false⟩, ⟨16, 18, true⟩, ⟨18, 2, false⟩, ⟨20, 24, true⟩, ⟨21, 25, true⟩, ⟨19, 23, true⟩, ⟨23, 3, false⟩, ⟨24, 4, false⟩, ⟨4, 31, true⟩, ⟨25, 5, false⟩, ⟨5, 32, true⟩, ⟨1, 28, true⟩, ⟨3, 30, true⟩, ⟨28, 32, true⟩, ⟨29, 35, true⟩, ⟨30, 26, false⟩, ⟨31, 27, false⟩, ⟨27, 34, true⟩, ⟨32, 26, false⟩, ⟨26, 33, true⟩, ⟨33, 6, false⟩, ⟨34, 7, false⟩, ⟨7, 63, true⟩, ⟨0, 59, true⟩, ⟨35, 8, false⟩, ⟨51, 53, true⟩, ⟨54, 57, true⟩, ⟨47, 50, true⟩, ⟨50, 2, false⟩, ⟨53, 8, false⟩, ⟨8, 64, true⟩, ⟨6, 62, true⟩, ⟨57, 12, false⟩, ⟨12, 68, true⟩, ⟨2, 61, true⟩, ⟨9, 65, true⟩, ⟨59, 63, true⟩, ⟨61, 58, false⟩, ⟨62, 58, false⟩, ⟨63, 58, false⟩, ⟨64, 58, false⟩, ⟨58, 65, true⟩, ⟨65, 68, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source009

namespace Source011

def rows : Rows := [8120, 8168, 8176, 640, 7936, 7168, 0, 0, 0, 0, 0, 0, 0]
private def cover : FirstBeatCoverEntry := ⟨rows,⟨[4116, 132, 68, 521, 2068, 4132, 137, 2084, 258, 1060, 1044, 522], [⟨5, 36, true⟩, ⟨13, 15, true⟩, ⟨15, 2, false⟩, ⟨17, 21, true⟩, ⟨20, 21, true⟩, ⟨23, 25, true⟩, ⟨25, 1, false⟩, ⟨1, 32, true⟩, ⟨31, 35, true⟩, ⟨0, 4, true⟩, ⟨4, 3, false⟩, ⟨32, 36, true⟩, ⟨30, 34, true⟩, ⟨34, 3, false⟩, ⟨35, 3, false⟩, ⟨36, 3, false⟩, ⟨3, 21, true⟩, ⟨21, 16, false⟩, ⟨16, 19, true⟩, ⟨19, 2, false⟩, ⟨44, 46, true⟩, ⟨47, 50, true⟩, ⟨40, 43, true⟩, ⟨43, 2, false⟩, ⟨46, 8, false⟩, ⟨50, 12, false⟩, ⟨55, 57, true⟩, ⟨58, 61, true⟩, ⟨51, 54, true⟩, ⟨54, 2, false⟩, ⟨57, 8, false⟩, ⟨8, 68, true⟩, ⟨6, 66, true⟩, ⟨61, 12, false⟩, ⟨12, 72, true⟩, ⟨2, 65, true⟩, ⟨9, 69, true⟩, ⟨65, 62, false⟩, ⟨66, 68, true⟩, ⟨68, 62, false⟩, ⟨62, 69, true⟩, ⟨69, 72, true⟩]⟩, ⟨[4129, 273, 138, 2081, 66, 2082, 1057, 2065, 529, 532, 4130, 4113, 1058, 276, 1041], [⟨5, 22, true⟩, ⟨3, 20, true⟩, ⟨13, 14, true⟩, ⟨14, 1, false⟩, ⟨18, 22, true⟩, ⟨16, 20, true⟩, ⟨20, 22, true⟩, ⟨22, 1, false⟩, ⟨24, 28, true⟩, ⟨26, 29, true⟩, ⟨23, 27, true⟩, ⟨27, 6, false⟩, ⟨28, 7, false⟩, ⟨29, 8, false⟩, ⟨8, 39, true⟩, ⟨2, 33, true⟩, ⟨31, 38, true⟩, ⟨33, 39, true⟩, ⟨30, 37, true⟩, ⟨37, 6, false⟩, ⟨38, 7, false⟩, ⟨39, 6, false⟩, ⟨42, 49, true⟩, ⟨44, 45, true⟩, ⟨53, 60, true⟩, ⟨55, 56, true⟩, ⟨64, 71, true⟩, ⟨1, 11, true⟩, ⟨11, 9, false⟩, ⟨49, 47, false⟩, ⟨47, 48, true⟩, ⟨40, 41, true⟩, ⟨41, 0, false⟩, ⟨45, 7, false⟩, ⟨48, 10, false⟩, ⟨60, 58, false⟩, ⟨58, 59, true⟩, ⟨51, 52, true⟩, ⟨52, 0, false⟩, ⟨56, 7, false⟩, ⟨7, 67, true⟩, ⟨6, 66, true⟩, ⟨59, 10, false⟩, ⟨10, 70, true⟩, ⟨0, 63, true⟩, ⟨9, 69, true⟩, ⟨63, 62, false⟩, ⟨66, 67, true⟩, ⟨67, 62, false⟩, ⟨62, 69, true⟩, ⟨70, 69, false⟩, ⟨69, 71, true⟩]⟩⟩
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => firstCoverDenied_of_stable_depth_two actual (cover.sound (by decide +kernel) ord)

#print axioms not_deep_seven

end Source011

end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources
