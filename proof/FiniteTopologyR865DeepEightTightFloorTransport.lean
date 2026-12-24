module

public import FiniteTopologyR865DeepEightTightCorePadding
public import FiniteTopologyR490FloorUpperBranches
public import FiniteTopologyR490FloorDeletionRows
import all FiniteTopologyCategoryDepthSupport

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightDeep

open Topology DeepEightSeedForms WeakTwoBlockDrop

/-- A retained root and second predecessor give the original lower-cover test
without searching the other ordered pairs during certificate replay. -/
theorem old_floor_five_check_of_root_pair {row : Rows} (root other : Fin 12)
    (minimal : R490FloorChecks.noPredecessor row root = true) (different : root ≠ other)
    (tips : 5 ≤ (R490FloorChecks.tipsFor row root other).length) :
    R490FloorChecks.branchFloorCheck 12 5 row = true := by
  apply List.any_eq_true.mpr
  refine ⟨root, List.mem_finRange root, Bool.and_eq_true_iff.mpr ⟨minimal, ?_⟩⟩
  apply List.any_eq_true.mpr
  exact ⟨other, List.mem_finRange other,
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true different, decide_eq_true tips⟩⟩

/-- The finite lower-cover obligation on the four original eleven-point seed families. -/
def TightDeepEightFloorCertificates : Prop :=
  ∀ {r : Nat}, 5 ≤ r → r ≤ 8 → ∀ {row : Rows},
    row ∈ beatPaddingRows 11 (rowsForSeed 8 r) 2 →
    ∀ (order : StrictOrder 13 row) (mark : CategoryOrder order),
      IsWeakPoint mark → ¬ (UpBeat mark ∨ DownBeat mark) →
      R490FloorChecks.branchFloorCheck 12 5 (R490FloorChecks.vertexDeletionRows row mark) = true

theorem target_floor_of_original_eleven_core_certificates
    (certificates : TightDeepEightFloorCertificates)
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (size : Nat.card P = 13) {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    (terminal : NoBeat t) (width : t.card = 11) (connected : orderComponentCount P = 1)
    (before : OrderCategoryDepthAt P 2 2 8 2) (marked : P) (weak : IsWeakPoint marked)
    (nonBeat : ¬ (UpBeat marked ∨ DownBeat marked)) {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet {p : P // p ≠ marked}) b) : 5 ≤ b := by
  obtain ⟨r, lower, upper, row, grown, order, mark, label, matched⟩ :=
    original_deep_eight_two_padding_source size path terminal width connected before marked
  have weakLocal := (isWeakPoint_orderIso_iff label mark).mpr (matched.symm ▸ weak)
  have nonBeatLocal : ¬ (UpBeat mark ∨ DownBeat mark) := by
    intro beat
    have mapped := ((upBeat_iff_orderIso_apply label mark).or
      (downBeat_iff_orderIso_apply label mark)).mp beat
    exact nonBeat (matched ▸ mapped)
  have check := certificates lower upper grown order mark weakLocal nonBeatLocal
  let deleted := R490FloorChecks.vertexDeletionRows_strictOrder order (show Fin 13 from mark)
  let standard := deleteMarkOrderIso order deleted mark (by
    intro a b
    let point : Fin 13 := mark
    have same : point.succAbove a = point.succAbove b ↔ a = b :=
      Fin.succAbove_right_injective.eq_iff
    have edge := R490FloorChecks.vertexDeletionRows_strict row point a b
    change (point.succAbove a = point.succAbove b ∨
      strict row (point.succAbove a).val (point.succAbove b).val = true) ↔
      (a = b ∨ strict (R490FloorChecks.vertexDeletionRows row point) a.val b.val = true)
    rw [same, edge])
  let markedLabels : {p : CategoryOrder order // p ≠ mark} ≃o {p : P // p ≠ marked} :=
    ⟨label.toEquiv.subtypeEquiv (fun p => not_congr (by
      change (p = mark) ↔ (label p = marked)
      rw [← matched, label.injective.eq_iff])), label.map_rel_iff'⟩
  exact R490FloorChecks.branchFloorCheck_sound deleted check
    (cover.of_homotopyEquiv (lowerSetHomeomorph (standard.trans markedLabels)).toHomotopyEquiv)

#print axioms old_floor_five_check_of_root_pair
#print axioms target_floor_of_original_eleven_core_certificates

end FiniteTopology.WeakTwoThirteenEightDeep
