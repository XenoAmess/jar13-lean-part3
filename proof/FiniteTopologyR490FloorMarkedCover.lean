module

public import FiniteTopologyR490FloorCompressedSurvivor
public import FiniteTopologyR490FloorDeletionRows
public import FiniteTopologyR490FloorUpperBranches
public import FiniteTopologyR490CertificateBanks
public import FiniteTopologyWeakPointSpace
public import FiniteTopologyGreedyWeakCheck

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open Topology WeakDeletionMaskedBeat WeakTwoBlockDrop

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem floor_of_marked_cover_check {n q b : Nat} {r : Rows} {targets : List Rows}
    (ord : StrictOrder (n+1) r) (checked : markedCoverFloorWithCore n q targets r = true)
    (bank : TargetFloorBank q targets) (x : CategoryOrder ord) (point : IsWeakPoint x)
    (notBeat : ¬ (UpBeat x ∨ DownBeat x))
    (cover : HasCategoricalOpenCover (WithLowerSet {y : CategoryOrder ord // y ≠ x}) b) : q ≤ b := by
  let label : Fin (n+1) := x
  have mark := List.all_eq_true.mp checked label (List.mem_finRange label)
  have yes : maskedWeak (upperMasks (n+1) r) (lowerMasks (n+1) r) label = true :=
    (maskedWeak_iff ord label).mpr
      ((greedyWeakCheck_iff ord List.nodup_range (fun _ => List.mem_range.mp) x.val).mpr
        ((weakWithin_iff_isWeakPoint ord label).mpr point))
  have no : maskedBeat (upperMasks (n+1) r) (lowerMasks (n+1) r) (fullMask (n+1)) label = false := by
    rw [maskedBeat_eq,activePoints_fullMask]
    exact Bool.eq_false_iff.mpr (fun beat => notBeat ((beatWithin_full_iff ord x).mp beat))
  simp only [yes,no,Bool.not_true,Bool.false_or,Bool.false_eq_true,if_false,
    Bool.or_eq_true,List.contains_iff_mem] at mark
  rcases mark with direct | core | known
  · let target := vertexDeletionRows_strictOrder ord label
    let iso : CategoryOrder target ≃o {y : CategoryOrder ord // y ≠ x} :=
      deleteMarkOrderIso ord target label (by
        intro i j
        simp only [labelLE, vertexDeletionRows_strict, Fin.succAbove_right_injective.eq_iff])
    exact branchFloorCheck_sound target direct (cover.of_homeomorph (lowerSetHomeomorph iso))
  · rw [fastCoreAfterDeletion_eq] at core
    let live := rowCoreAfterDeletion (n+1) r x.val
    let model := compressedOrder ord (live := live) (fun _ h => rowCoreAfterDeletion_bounded h)
    exact branchFloorCheck_sound model core (cover_of_compressed_survivor ord x cover)
  · rw [fastCoreAfterDeletion_eq] at known
    let live := rowCoreAfterDeletion (n+1) r x.val
    let model := compressedOrder ord (live := live) (fun _ h => rowCoreAfterDeletion_bounded h)
    exact bank model (by simp [compressedRows]) known (cover_of_compressed_survivor ord x cover)


#print axioms floor_of_marked_cover_check

end FiniteTopology.R490FloorChecks
