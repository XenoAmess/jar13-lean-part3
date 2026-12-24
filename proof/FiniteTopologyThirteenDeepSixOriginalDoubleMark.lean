module

public import FiniteTopologyR490FloorMarkedCover
public import FiniteTopologyR490ArchivedFastBranchCheck
public import FiniteTopologyLSCommutingBeatDeletion
import all FiniteTopologyCategoryDepthSupport

@[expose] public section
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
namespace FiniteTopology.R490FloorChecks

open Topology WeakDeletionMaskedBeat WeakTwoBlockDrop

-- The row check for an actual strict-side extremum.
def upDominator {n : Nat} (r : Rows) (y d : Fin n) : Bool :=
  strict r y.val d.val && (List.finRange n).all fun z =>
    !strict r y.val z.val || decide (labelLE r d z)

def downDominator {n : Nat} (r : Rows) (y d : Fin n) : Bool :=
  strict r d.val y.val && (List.finRange n).all fun z =>
    !strict r z.val y.val || decide (labelLE r z d)

theorem upDominator_sound {n : Nat} {r : Rows} (order : StrictOrder n r)
    {y d : Fin n} (hit : upDominator r y d = true) :
    BeatDominatedBy (show CategoryOrder order from y) (show CategoryOrder order from d) := by
  obtain ⟨lt,all⟩ := Bool.and_eq_true_iff.mp hit
  refine Or.inl ⟨lt,fun z zy => ?_⟩
  have checked := List.all_eq_true.mp all z (List.mem_finRange z)
  have strictZY : strict r y.val z.val = true := zy
  change labelLE r d z
  simpa only [strictZY,Bool.not_true,Bool.false_or,decide_eq_true_eq] using checked

theorem downDominator_sound {n : Nat} {r : Rows} (order : StrictOrder n r)
    {y d : Fin n} (hit : downDominator r y d = true) :
    BeatDominatedBy (show CategoryOrder order from y) (show CategoryOrder order from d) := by
  obtain ⟨lt,all⟩ := Bool.and_eq_true_iff.mp hit
  refine Or.inr ⟨lt,fun z zy => ?_⟩
  have checked := List.all_eq_true.mp all z (List.mem_finRange z)
  have strictZY : strict r z.val y.val = true := zy
  change labelLE r z d
  simpa only [strictZY,Bool.not_true,Bool.false_or,decide_eq_true_eq] using checked

def wrongDominator (n : Nat) (r : Rows) (x : Fin n) : Bool :=
  let up := upperMasks n r
  let down := lowerMasks n r
  (List.finRange n).any fun y =>
    decide (x ≠ y) && maskedBeat up down (fullMask n) y &&
      (List.finRange n).any fun d =>
        decide (d ≠ x) && (upDominator r y d || downDominator r y d)

theorem wrongDominator_false {n : Nat} {r : Rows} (order : StrictOrder n r)
    (x : CategoryOrder order) (rigid : ∀ {y d : CategoryOrder order},
      x ≠ y → BeatDominatedBy y d → d = x) :
    wrongDominator n r x = false := by
  apply Bool.eq_false_iff.mpr
  intro rejected
  obtain ⟨y,_,atY⟩ := List.any_eq_true.mp rejected
  obtain ⟨candidate,atD⟩ := Bool.and_eq_true_iff.mp atY
  have away : (show Fin n from x) ≠ y := of_decide_eq_true (Bool.and_eq_true_iff.mp candidate).1
  obtain ⟨d,_,found⟩ := List.any_eq_true.mp atD
  obtain ⟨diff,direction⟩ := Bool.and_eq_true_iff.mp found
  have attached : BeatDominatedBy (show CategoryOrder order from y) (show CategoryOrder order from d) := by
    simp only [Bool.or_eq_true] at direction
    exact direction.elim (upDominator_sound order) (downDominator_sound order)
  have ne : d ≠ (show Fin n from x) := of_decide_eq_true diff
  exact ne (rigid away attached)

theorem noPredecessor_eq_true_iff {n : Nat} {r : Rows} (order : StrictOrder n r)
    (point : CategoryOrder order) : noPredecessor r point = true ↔ IsMin point := by
  simp only [noPredecessor,List.all_eq_true,List.mem_finRange,true_implies,Bool.not_eq_true']
  constructor
  · intro absent y below
    by_contra! reverse
    have proper : strict r y.val point.val = true := lt_of_le_of_ne below (fun equal => reverse (equal ▸ le_rfl))
    exact Bool.false_ne_true ((absent y).symm.trans proper)
  · intro minimal y
    cases row : strict r y.val point.val
    · rfl
    · exact False.elim (minimal.not_lt (show (show CategoryOrder order from y) < point from row))

def rejectedTwoBeatMark (n : Nat) (base r : Rows) (x : Fin n) (targets : List Rows) : Bool :=
  let mark := x.castSucc.castSucc
  let upper := upperMasks (n+2) r
  let lower := lowerMasks (n+2) r
  noSuccessor base x ||
    (noPredecessor base x && !noPredecessor r mark) ||
    maskedBeat upper lower (fullMask (n+2)) mark ||
    !maskedWeak upper lower mark ||
    wrongDominator (n+2) r mark ||
    branchFloorCheckFast (n+1) 4 (vertexDeletionRows r mark) ||
    (let live := fastCoreAfterDeletion upper lower mark
     let reduced := compressedRows r live
     branchFloorCheckFast live.length 4 reduced || targets.contains reduced)

theorem four_of_rejected_double_mark
    {n : Nat} {base r : Rows} {targets : List Rows}
    (seed : StrictOrder n base) (source : StrictOrder (n+2) r) (x : Fin n)
    (checked : rejectedTwoBeatMark n base r x targets = true)
    (notMax : ¬ IsMax (show CategoryOrder seed from x))
    (role : ¬ IsMin (show CategoryOrder seed from x) ∨
      IsMin (show CategoryOrder source from x.castSucc.castSucc))
    (point : IsWeakPoint (show CategoryOrder source from x.castSucc.castSucc))
    (notBeat : ¬ (UpBeat (show CategoryOrder source from x.castSucc.castSucc) ∨
      DownBeat (show CategoryOrder source from x.castSucc.castSucc)))
    (rigid : ∀ {y d : CategoryOrder source}, x.castSucc.castSucc ≠ y →
      BeatDominatedBy y d → d = x.castSucc.castSucc)
    (bank : TargetFloorBank 4 targets) {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet {y : CategoryOrder source // y ≠ x.castSucc.castSucc}) b) :
    4 ≤ b := by
  let mark : CategoryOrder source := x.castSucc.castSucc
  have maxAbsent : noSuccessor base x = false :=
    Bool.eq_false_iff.mpr fun yes => notMax ((noSuccessor_iff seed x).mp yes)
  have roleAccepted : (noPredecessor base x && !noPredecessor r mark) = false := by
    rcases role with no | yes
    · have h : noPredecessor base x = false :=
        Bool.eq_false_iff.mpr fun yes => no ((noPredecessor_eq_true_iff seed x).mp yes)
      simp only [h,Bool.false_and]
    · have h : noPredecessor r mark = true := (noPredecessor_eq_true_iff source mark).mpr yes
      simp only [h,Bool.not_true,Bool.and_false]
  have yes : maskedWeak (upperMasks (n+2) r) (lowerMasks (n+2) r) mark = true :=
    (maskedWeak_iff source mark).mpr
      ((greedyWeakCheck_iff source List.nodup_range (fun _ => List.mem_range.mp) mark.val).mpr
        ((weakWithin_iff_isWeakPoint source mark).mpr point))
  have no : maskedBeat (upperMasks (n+2) r) (lowerMasks (n+2) r) (fullMask (n+2)) mark = false := by
    rw [maskedBeat_eq,activePoints_fullMask]
    exact Bool.eq_false_iff.mpr (fun beat => notBeat ((beatWithin_full_iff source mark).mp beat))
  have rightDominator := wrongDominator_false source mark rigid
  let markFin : Fin (n+2) := x.castSucc.castSucc
  have eqLive : R490FloorChecks.fastCoreAfterDeletion (upperMasks (n+2) r) (lowerMasks (n+2) r) mark = rowCoreAfterDeletion (n+2) r mark.val := R490FloorChecks.fastCoreAfterDeletion_eq r markFin
  have cases : branchFloorCheck (n+1) 4 (vertexDeletionRows r mark) = true ∨
      branchFloorCheck (rowCoreAfterDeletion (n+2) r mark.val).length 4
        (compressedRows r (rowCoreAfterDeletion (n+2) r mark.val)) = true ∨
      compressedRows r (rowCoreAfterDeletion (n+2) r mark.val) ∈ targets := by
    simpa only [rejectedTwoBeatMark, ← show mark = x.castSucc.castSucc by rfl,
      maxAbsent,roleAccepted,yes,no,rightDominator,Bool.not_true,Bool.false_or,
      eqLive,branchFloorCheckFast_eq,Bool.or_eq_true,
      or_assoc,List.contains_iff_mem] using checked
  rcases cases with actual | reduced | listed
  · let target := vertexDeletionRows_strictOrder source (show Fin (n+2) from mark)
    let iso : CategoryOrder target ≃o {y : CategoryOrder source // y ≠ mark} :=
      deleteMarkOrderIso source target mark (by
        intro i j
        have same : markFin.succAbove i = markFin.succAbove j ↔ i = j :=
          Fin.succAbove_right_injective.eq_iff
        have edge := vertexDeletionRows_strict r markFin i j
        change (markFin.succAbove i = markFin.succAbove j ∨
          strict r (markFin.succAbove i).val (markFin.succAbove j).val = true) ↔
          (i = j ∨ strict (vertexDeletionRows r markFin) i.val j.val = true)
        rw [same,edge])
    exact branchFloorCheck_sound target actual (cover.of_homeomorph (lowerSetHomeomorph iso))
  · let live := rowCoreAfterDeletion (n+2) r mark.val
    let model := compressedOrder source (live := live) (fun _ h => rowCoreAfterDeletion_bounded h)
    exact branchFloorCheck_sound model reduced (cover_of_compressed_survivor source mark cover)
  · let live := rowCoreAfterDeletion (n+2) r mark.val
    let model := compressedOrder source (live := live) (fun _ h => rowCoreAfterDeletion_bounded h)
    exact bank model (by simp [compressedRows]) listed (cover_of_compressed_survivor source mark cover)

#print axioms wrongDominator_false
#print axioms noPredecessor_eq_true_iff
#print axioms four_of_rejected_double_mark

end FiniteTopology.R490FloorChecks
