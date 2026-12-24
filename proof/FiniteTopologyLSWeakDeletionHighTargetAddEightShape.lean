module

public import FiniteTopologyLSWeakDeletionHighTargetRetractAddSix
public import FiniteTopologySharpRiseElementary

@[expose] public section

/-! Necessary layer counts at the sharp source size for an ordinary rise. -/

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u

/-- At the sharp source size b+8, the survivor is beat-free and its
triple (minima, middle points, maxima) belongs to the specified finite list. -/
theorem target_layer_shape_of_weakDeletion_rise_add_eight
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    [Fintype {y : P // y ≠ x}] {a b : Nat} (bLow : 2 ≤ b)
    (size : Nat.card P ≤ b + 8) (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b) (rise : a < b) :
    let Q := {y : P // y ≠ x}
    NoBeat Q ∧ ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
      ({(2, 4, b + 1), (2, 5, b), (3, 3, b + 1), (3, 4, b),
        (4, 2, b + 1), (4, 3, b)} : Finset (Nat × Nat × Nat)) := by
  classical
  let Q := {y : P // y ≠ x}
  let d : WeakDeletionOrderRetract x Q := WeakDeletionOrderRetract.identity x
  have core := noBeat_target_of_weakDeletion_rise_add_eight weak connected bLow size before after rise
  have lower := card_ge_retractOrdinary_add_seven_of_weakDeletion_rise weak connected d bLow before after rise
  have one := deletedCard_add_one x
  change Nat.card Q + 1 = Nat.card P at one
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
  change NoBeat Q ∧ ((minima Q).card, (middle Q).card, (maxima Q).card) ∈
    ({(2, 4, b + 1), (2, 5, b), (3, 3, b + 1), (3, 4, b),
      (4, 2, b + 1), (4, 3, b)} : Finset (Nat × Nat × Nat))
  refine ⟨core,?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have atLeastTwo : 1 < (middle Q).card := by
    by_contra! oneMid
    obtain ⟨m, hm⟩ := Finset.card_pos.mp midPos
    have only (y : Q) (ym : IsMiddle y) : y = m :=
      Finset.card_le_one.mp oneMid y (mem_middle.mpr ym) m hm
    exact after.2 _ rise (d.hasCategoricalOpenCover_of_unique_middle weak p path m only before.1)
  by_cases two : (middle Q).card ≤ 2
  · obtain ⟨i, im, j, jm, ij⟩ := Finset.one_lt_card.mp atLeastTwo
    have minimaFour : 4 ≤ (minima Q).card := by
      by_contra! minimaSmall
      exact after.2 _ rise (d.hasCategoricalOpenCover_of_three_minima_two_middle weak core (by omega)
        two noIsolated (mem_middle.mp im) (mem_middle.mp jm) ij before.1)
    have maximaMore : b < (maxima Q).card := by
      by_contra! tight
      have same : b = (maxima Q).card := by omega
      have bound := maxima_card_le_of_separating_weakDeletion_charts d
        (d.two_maxima_separated_of_two_middle_tight weak core paths two (same ▸ after)
          (mem_middle.mp im) (mem_middle.mp jm) ij) before.1
      omega
    omega
  by_cases minTwo : (minima Q).card ≤ 2
  · have midFour : 4 ≤ (middle Q).card := by
      by_contra! midSmall
      exact after.2 _ rise (d.hasCategoricalOpenCover_of_two_minima_three_middle weak core noIsolated
        minTwo (by omega) p before.1)
    by_cases four : (middle Q).card ≤ 4
    · have maximaMore : b < (maxima Q).card := by
        by_contra! tight
        have same : b = (maxima Q).card := by omega
        have bound := maxima_card_le_sourceOrdinary_of_weakDeletion_two_minima_four_middle_tight
          d weak core noIsolated minTwo four (same ▸ after) before.1
        omega
      omega
    · omega
  · by_cases minThree : (minima Q).card ≤ 3
    · by_cases midThree : (middle Q).card ≤ 3
      · have maximaMore : b < (maxima Q).card := by
          by_contra! tight
          have same : b = (maxima Q).card := by omega
          have bound := maxima_card_le_sourceOrdinary_of_weakDeletion_three_minima_three_middle_tight
            d weak core noIsolated minThree midThree (same ▸ after) before.1
          omega
        omega
      · omega
    · omega

#print axioms target_layer_shape_of_weakDeletion_rise_add_eight

end FiniteTopology
