module

public import FiniteTopologyR865Original227SplitMarkFloor

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open WeakDeletionMaskedBeat R490FloorChecks WeakDeletionAddSixTwoBeatRawFloor7

def original227LastDominatorListCheck (r : Rows) (second : Fin 12 × DownUpDescriptor) : Bool :=
  let w := second.1
  if w.val < 11 then
    let full := appendDownUp 12 r second.2
    markFloorCheckOnMasks 12 3 encodedTargetRows full (upperMasks 13 full)
      (appendLowerCache 12 (lowerMasks 12 r) second.2) w.castSucc
  else true

theorem original227_last_dominator_list_check_eq (r : Rows) :
    original227LastDominatorListCheck r = original227LastDominatorCheck r := by
  funext second
  simp only [original227LastDominatorListCheck, original227LastDominatorCheck,
    markFloorOnOriginalTwoBeatIndex_eq]

#print axioms original227_last_dominator_list_check_eq

end FiniteTopology.WeakDeletionAddSixTwoBeat
