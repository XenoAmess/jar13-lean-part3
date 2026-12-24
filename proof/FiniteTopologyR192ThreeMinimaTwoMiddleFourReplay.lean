module

public import FiniteTopologyR192ThreeMinimaTwoMiddleFourFloor
public import Std.Data.HashSet.Lemmas

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Std ObstructionStructure WeakDeletionLevelLayouts WeakDeletionMaskedBeat WeakTwoBlockDrop
open R490FloorChecks R192RestoredOldCovers R192RetainedAlignment OneBeatOldPeaks

def oldRows : HashSet Rows :=
  HashSet.ofList (oldCoverRows.map (·.source.toList))

def survivorRows : HashSet (Nat × Rows) :=
  HashSet.ofList (threeColorRows.map fun e => (e.width,e.source.toList))

private theorem oldRows_eq (r : Rows) :
    oldRows.contains r = originalOldCoverHolds r := by
  apply Bool.eq_iff_iff.mpr
  simp only [oldRows,HashSet.contains_ofList,List.contains_iff_mem, List.mem_map,
    originalOldCoverHolds,List.any_eq_true,beq_iff_eq]

private theorem survivorRows_eq {n : Nat} (r : Rows) (x : Fin n) :
    let live := fastCoreAfterDeletion (upperMasks n r) (lowerMasks n r) x
    survivorRows.contains (live.length,compressedRows r live) =
      originalThreeColourHolds r x := by
  apply Bool.eq_iff_iff.mpr
  simp only [survivorRows, HashSet.contains_ofList,List.contains_iff_mem,List.mem_map,
    originalThreeColourHolds,List.any_eq_true,Bool.and_eq_true,
    beq_iff_eq,Prod.mk.injEq]

def markAcceptedCached (seed : Rows) (mark : Fin 12) (desc : DownUpDescriptor) : Bool :=
  let r := appendDownUp 12 seed desc
  let up := upperMasks 13 r
  let down := lowerMasks 13 r
  !maskedWeak up down mark.castSucc ||
    maskedBeat up down (fullMask 13) mark.castSucc ||
    ExposedRowFour.survivorCheck 13 r mark.castSucc ||
      (let live := fastCoreAfterDeletion up down mark.castSucc
       survivorRows.contains (live.length,compressedRows r live))

def coveredCached (seed : Rows) : Bool :=
  coreRejected 12 3 7 6 seed || oldRows.contains seed ||
    (List.finRange 12).all fun mark =>
      !meetsPeakThreshold 3 seed mark ||
        (beatInsertionDescriptorsAtDominator seed mark).all (markAcceptedCached seed mark)

theorem coveredCached_eq (r : Rows) : coveredCached r = covered r := by
  have accept (m : Fin 12) : markAcceptedCached r m = markAccepted r m := by
    funext desc
    simp only [markAcceptedCached,markAccepted,survivorRows_eq]
  simp only [coveredCached,covered,oldRows_eq,accept]

def raw : List Rows := layouts 3 2 7
def first := raw.take 9000
def second := (raw.drop 9000).take 9000
def third := (raw.drop 9000).drop 9000

theorem split : layouts 3 2 7 = first ++ (second ++ third) := by
  simp only [first,second,third,List.take_append_drop,raw]

#print axioms coveredCached_eq
#print axioms split

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor