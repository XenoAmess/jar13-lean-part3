module

public import FiniteTopologyLSWeakDeletionHighTargetRetractAddSix
public import FiniteTopologySharpRiseElementary

@[expose] public section

/-! Necessary layer counts one point beyond the sharp source size for an ordinary rise. -/

namespace FiniteTopology

open Set Topology ObstructionStructure


universe u

private def extraLayerTable : Finset (Nat × Nat × Nat) :=
  {(2, 4, 1), (3, 3, 1), (4, 2, 1),
    (2, 4, 2), (3, 3, 2), (4, 2, 2),
    (2, 5, 0), (3, 4, 0), (4, 3, 0),
    (2, 5, 1), (3, 4, 1), (4, 3, 1), (5, 2, 1),
    (2, 6, 0), (3, 5, 0), (4, 4, 0), (5, 3, 0)}

private def extraLayerCheck (i j k : Fin 9) : Bool :=
  !(decide (2 ≤ i.val) && decide (2 ≤ j.val) &&
    decide (7 ≤ i.val + j.val + k.val) && decide (i.val + j.val + k.val ≤ 8) &&
    (!decide (j.val = 2) || (decide (4 ≤ i.val) && !decide (k.val = 0))) &&
    (!decide (i.val = 2) || decide (4 ≤ j.val)) &&
    (!decide (i.val = 2) || !decide (j.val = 4) || !decide (k.val = 0)) &&
    (!decide (i.val = 3) || !decide (j.val = 3) || !decide (k.val = 0))) ||
    decide ((i.val, j.val, k.val) ∈ extraLayerTable)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem extraLayerCheck_all :
    (List.finRange 9).all (fun i => (List.finRange 9).all (fun j =>
      (List.finRange 9).all (fun k => extraLayerCheck i j k))) = true := by
  decide

private theorem extraLayerTable_complete (i j k : Fin 9)
    (il : 2 ≤ i.val) (jl : 2 ≤ j.val)
    (low : 7 ≤ i.val + j.val + k.val) (up : i.val + j.val + k.val ≤ 8)
    (midTwo : j.val = 2 → 4 ≤ i.val ∧ k.val ≠ 0)
    (minTwo : i.val = 2 → 4 ≤ j.val)
    (twoFour : i.val = 2 → j.val = 4 → k.val ≠ 0)
    (threeThree : i.val = 3 → j.val = 3 → k.val ≠ 0) :
    (i.val, j.val, k.val) ∈ extraLayerTable := by
  have raw :=
    List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp extraLayerCheck_all i (List.mem_finRange _))
      j (List.mem_finRange _)) k (List.mem_finRange _)
  have midGate :
      (!decide (j.val = 2) || (decide (4 ≤ i.val) && !decide (k.val = 0))) = true := by
    by_cases h : j.val = 2
    · simp [h, (midTwo h).1, (midTwo h).2]
    · simp [h]
  have minGate : (!decide (i.val = 2) || decide (4 ≤ j.val)) = true := by
    by_cases h : i.val = 2
    · simp [h, minTwo h]
    · simp [h]
  have twoGate : (!decide (i.val = 2) || !decide (j.val = 4) || !decide (k.val = 0)) = true := by
    by_cases h : i.val = 2 <;> by_cases g : j.val = 4
    · simp [h, g, twoFour h g]
    · simp [h, g]
    · simp [h]
    · simp [h]
  have threeGate : (!decide (i.val = 3) || !decide (j.val = 3) || !decide (k.val = 0)) = true := by
    by_cases h : i.val = 3 <;> by_cases g : j.val = 3
    · simp [h, g, threeThree h g]
    · simp [h, g]
    · simp [h]
    · simp [h]
  simpa only [extraLayerCheck, il, jl, low, up, decide_true, Bool.true_and, Bool.and_true,
    midGate, minGate, twoGate, threeGate, Bool.not_true, Bool.false_or, decide_eq_true_eq] using raw

/-- Layer counts for any beat-free retract of the deletion target with at
most `b + 8` points. This includes a source of one point over the sharp
budget and applies independently of whether its raw deletion has beats. -/
theorem target_layer_shape_of_weakDeletion_retract_rise_add_eight
    {P Q : Type u} [PartialOrder P] [Finite P] [PartialOrder Q] [Fintype Q]
    {x : P} (weak : IsWeakPoint x) (connected : orderComponentCount P = 1)
    (d : WeakDeletionOrderRetract x Q) (core : NoBeat Q)
    {a b : Nat} (bLow : 2 ≤ b) (size : Nat.card Q ≤ b + 8)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet Q) b) (rise : a < b) :
    ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
      ({(2, 4, b + 1), (3, 3, b + 1), (4, 2, b + 1),
        (2, 4, b + 2), (3, 3, b + 2), (4, 2, b + 2),
        (2, 5, b), (3, 4, b), (4, 3, b),
        (2, 5, b + 1), (3, 4, b + 1), (4, 3, b + 1), (5, 2, b + 1),
        (2, 6, b), (3, 5, b), (4, 4, b), (5, 3, b)} : Finset (Nat × Nat × Nat)) := by
  classical
  have lower := card_ge_retractOrdinary_add_seven_of_weakDeletion_rise weak connected d bLow before after rise
  obtain ⟨p,path⟩ := d.exists_reach weak connected
  have paths (r s : Q) : (comparabilitySetoid Q).r r s :=
    (comparabilitySetoid Q).trans (path r) ((comparabilitySetoid Q).symm (path s))
  letI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := not_isolated_of_connected p path
  have minimaLow : 2 ≤ (minima Q).card := minima_card_ge_two core noIsolated
  have maximaLow : b ≤ (maxima Q).card := Nat.le_of_not_gt
    fun less => after.2 _ less (hasCategoricalOpenCover_maxima Q)
  have partition := ObstructionStructure.level_card_sum noIsolated
  rw [← Nat.card_eq_fintype_card] at partition
  have midPos : 0 < (middle Q).card := by
    apply Nat.pos_of_ne_zero
    intro none
    have height : HeightLEOne Q := fun {_ v _} uv vw => by
      have hmid : v ∈ middle Q :=
        mem_middle.mpr ⟨fun minimum => minimum.not_lt uv, fun maximum => maximum.not_lt vw⟩
      rw [Finset.card_eq_zero.mp none] at hmid
      simp at hmid
    have sourcePath := (orderComponentCount_eq_one_iff_connected x).mp connected
    exact after.2 _ rise (hasCategoricalOpenCover_of_weakDeletion_heightLEOne_retract
      x weak sourcePath d.embed d.retract d.fixed height before.1)
  have atLeastTwo : 1 < (middle Q).card := by
    by_contra! oneMid
    obtain ⟨m, hm⟩ := Finset.card_pos.mp midPos
    have only (y : Q) (ym : IsMiddle y) : y = m :=
      Finset.card_le_one.mp oneMid y (mem_middle.mpr ym) m hm
    exact after.2 _ rise (d.hasCategoricalOpenCover_of_unique_middle weak p path m only before.1)
  let minCount := (minima Q).card
  let midCount := (middle Q).card
  let maxCount := (maxima Q).card
  let excess := maxCount - b
  change b ≤ maxCount at maximaLow
  change 2 ≤ minCount at minimaLow
  change 1 < midCount at atLeastTwo
  change midCount + minCount + maxCount = Nat.card Q at partition
  have maxSum : b + excess = maxCount := Nat.add_sub_of_le maximaLow
  have sumLower : 7 ≤ minCount + midCount + excess := by omega
  have sumUpper : minCount + midCount + excess ≤ 8 := by omega
  have middleTwo (two : midCount = 2) : 4 ≤ minCount ∧ excess ≠ 0 := by
    obtain ⟨i, im, j, jm, ij⟩ := Finset.one_lt_card.mp atLeastTwo
    have minimaFour : 4 ≤ minCount := by
      by_contra! minimaSmall
      exact after.2 _ rise (d.hasCategoricalOpenCover_of_three_minima_two_middle weak core (by omega)
        two.le noIsolated (mem_middle.mp im) (mem_middle.mp jm) ij before.1)
    have maximaMore : b < maxCount := by
      by_contra! tight
      have same : b = (maxima Q).card := by change b = maxCount; omega
      have bound := maxima_card_le_of_separating_weakDeletion_charts d
        (d.two_maxima_separated_of_two_middle_tight weak core paths two.le (same ▸ after)
          (mem_middle.mp im) (mem_middle.mp jm) ij) before.1
      omega
    exact ⟨minimaFour, by omega⟩
  have minimaTwo (two : minCount = 2) : 4 ≤ midCount := by
    by_contra! midSmall
    change midCount < 4 at midSmall
    have restrict : (middle Q).card ≤ 3 := by change midCount ≤ 3; omega
    exact after.2 _ rise (d.hasCategoricalOpenCover_of_two_minima_three_middle weak core noIsolated
      two.le restrict p before.1)
  have tightTwoFour (two : minCount = 2) (four : midCount = 4) : excess ≠ 0 := by
    intro zero
    have same : b = (maxima Q).card := by change b = maxCount; omega
    have bound := maxima_card_le_sourceOrdinary_of_weakDeletion_two_minima_four_middle_tight
      d weak core noIsolated two.le four.le (same ▸ after) before.1
    omega
  have tightThreeThree (threeMin : minCount = 3) (threeMid : midCount = 3) : excess ≠ 0 := by
    intro zero
    have same : b = (maxima Q).card := by change b = maxCount; omega
    have bound := maxima_card_le_sourceOrdinary_of_weakDeletion_three_minima_three_middle_tight
      d weak core noIsolated threeMin.le threeMid.le (same ▸ after) before.1
    omega
  let i : Fin 9 := ⟨minCount, by omega⟩
  let j : Fin 9 := ⟨midCount, by omega⟩
  let k : Fin 9 := ⟨excess, by omega⟩
  have raw := extraLayerTable_complete i j k minimaLow (show 2 ≤ midCount from by omega) sumLower sumUpper
    middleTwo minimaTwo tightTwoFour tightThreeThree
  have member : (minCount, midCount, excess) ∈ extraLayerTable := raw
  have image := Finset.mem_image_of_mem
    (f := fun t : Nat × Nat × Nat => (t.1, t.2.1, b + t.2.2)) member
  simpa only [extraLayerTable, Finset.image_insert, Finset.image_singleton,
    maxSum, minCount, midCount, maxCount, Nat.add_zero] using image

#print axioms target_layer_shape_of_weakDeletion_retract_rise_add_eight

end FiniteTopology
