module

public import FiniteTopologyR865OriginalTwoBeatMiddleMarkTransfer
public import FiniteTopologyR865OriginalTwoBeatTarget7Index
public import FiniteTopologyR865OriginalTwoBeatRowsCached

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open Topology WeakDeletionMaskedBeat R490FloorChecks WeakDeletionAddSixTwoBeatRawFloor7

def original227LastDominatorCheck (r : Rows) (second : Fin 12 × DownUpDescriptor) : Bool :=
  let w := second.1
  if w.val < 11 then
    let full := appendDownUp 12 r second.2
    markFloorOnOriginalTwoBeatIndex 12 3 full (upperMasks 13 full)
      (appendLowerCache 12 (lowerMasks 12 r) second.2) w.castSucc
  else true

theorem original227_floor_of_split_marks
    {r : Rows} {e : DownUpDescriptor} {targets : List Rows}
    (middle : StrictOrder 12 r)
    (full : StrictOrder 13 (appendDownUp 12 r e))
    (p x : Fin 11) (w : Fin 12)
    (hit : x = p ∨ x.castSucc = w)
    (attached : e.IsBeatInsertionWith r w)
    (middleChecked : markFloorCheck 11 3 targets r p.castSucc = true)
    (lastChecked : original227LastDominatorCheck r (w,e) = true)
    (bank : TargetFloorBank 3 targets)
    (before : HasOrdinaryCategory (WithLowerSet (CategoryOrder full)) 7)
    (weak : IsWeakPoint (show CategoryOrder full from x.castSucc.castSucc))
    (notBeat : ¬ (UpBeat (show CategoryOrder full from x.castSucc.castSucc) ∨
      DownBeat (show CategoryOrder full from x.castSucc.castSucc)))
    {b : Nat}
    (cover : HasCategoricalOpenCover
      (WithLowerSet {z : CategoryOrder full // z ≠ x.castSucc.castSucc}) b) : 3 ≤ b := by
  by_cases same : x.castSucc = w
  · subst w
    have finalChecked : markFloorCheck 12 3 encodedTargetRows
        (appendDownUp 12 r e) x.castSucc.castSucc = true := by
      simpa only [original227LastDominatorCheck, Prod.fst, Prod.snd,
        if_pos (show (x.castSucc : Fin 12).val < 11 from x.isLt),
        appendLowerCache_eq, markFloorOnOriginalTwoBeatIndex_eq, markFloorCheck] using lastChecked
    have targetFloor : TargetFloorBank 3 encodedTargetRows := by
      intro n count rows ord length member covers
      exact (by decide : 3 ≤ 4).trans (encodedTargetFloor ord length member covers)
    exact ordinary_floor_of_markFloorCheck full (show CategoryOrder full from x.castSucc.castSucc)
      finalChecked targetFloor weak notBeat cover
  · have first := hit.resolve_right same
    subst x
    exact ordinary_floor_of_preserved_middle_mark middle full p.castSucc w same attached middleChecked
      bank (by decide) before weak cover

#print axioms original227_floor_of_split_marks

end FiniteTopology.WeakDeletionAddSixTwoBeat
