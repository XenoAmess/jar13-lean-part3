module

public import FiniteTopology
public import FiniteTopologyBeatReduction
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSStable
public import FiniteTopologyLSWeakDeletionHeightOneBeatCore
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddle
public import FiniteTopologyLSWeakDeletionHighTargetTwoMiddle
public import FiniteTopologyLSWeakDeletionOrdinaryExtremal
public import FiniteTopologyLSWeakDeletionOrdinaryNearMinimum
public import FiniteTopologyObstructionStructure
public import FiniteTopologyOrderComponents
public import FiniteTopologySharpRiseElementary
public import FiniteTopologySmallLSBipartiteFamily
public import FiniteTopologySmallLSComponents
public import FiniteTopologySmallLSConnectedOrdinaryMinimum
public import FiniteTopologySmallLSCoreReduction
public import FiniteTopologyStructure
public import FiniteTopologyWeakDeletionComponentEquivalence
public import FiniteTopologyWeakPointGraph
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

/-- An ordinary-category rise is impossible if the connected target has
ordinary category b at least two on at most b+4 vertices. -/
theorem ordinary_category_le_of_weakDeletion_target_add_four
    {P : Type*} [PartialOrder P] [Finite P] (x : P) (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1) {a b : Nat} (bLow : 2 ≤ b)
    (budget : Nat.card {y : P // y ≠ x} ≤ b + 4)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b) : b ≤ a := by
  classical
  let Q := {y : P // y ≠ x}
  change Nat.card Q ≤ b + 4 at budget
  have reachP := (orderComponentCount_eq_one_iff_connected x).mp connected
  have connectedQ : orderComponentCount Q = 1 :=
    (orderComponentCount_delete_weakPoint x weak).trans connected
  obtain ⟨q⟩ : Nonempty Q := nonempty_delete_weakPoint x weak
  have reachQ := (orderComponentCount_eq_one_iff_connected q).mp connectedQ
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Nonempty Q := ⟨q⟩
  by_cases core : NoBeat Q
  · have lower := connected_ordinary_add_two_le_card Q q reachQ bLow after
    letI : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have noIsolated := not_isolated_of_connected q reachQ
    have minCount := minima_card_ge_two core noIsolated
    have maxCount : b ≤ (maxima Q).card := Nat.le_of_not_gt
      fun less => after.2 _ less (hasCategoricalOpenCover_maxima Q)
    have total := ObstructionStructure.level_card_sum noIsolated
    rw [← Nat.card_eq_fintype_card] at total
    by_cases h : (middle Q).card = 0
    · have height : HeightLEOne Q := fun {u v w} uv vw => by
        have mid : v ∈ middle Q :=
          mem_middle.mpr ⟨fun minimum => minimum.not_lt uv, fun maximum => maximum.not_lt vw⟩
        rw [Finset.card_eq_zero.mp h] at mid
        simp at mid
      exact ordinary_category_le_of_weakDeletion_heightLEOne_retract (C := Q) x weak reachP
        OrderHom.id OrderHom.id (fun _ => rfl) height
        ⟨ContinuousMap.HomotopyEquiv.refl _⟩ before after
    have positive : 0 < (middle Q).card := Nat.pos_of_ne_zero h
    have few : (middle Q).card ≤ 2 := by omega
    have separation : ∀ {u v : Q}, IsMax u → IsMax v → u ≠ v →
        ∀ {U : Set (WithLowerSet P)}, WithLowerSet.toLowerSet u.val ∈ U →
          WithLowerSet.toLowerSet v.val ∈ U → ¬ IsCategoricalOpen U := by
      intro u v um vm ne U hu hv
      by_cases small : (middle Q).card ≤ 1
      · obtain ⟨z, zm⟩ := Finset.card_pos.mp positive
        have uniq (y : Q) (ym : IsMiddle y) : y = z :=
          Finset.card_le_one.mp small y (mem_middle.mpr ym) z zm
        have enough := (extrema_three_of_middle_singleton core (mem_middle.mp zm) uniq).1
        have eq : b = (maxima Q).card := by omega
        have atMost : (minima Q).card ≤ 3 := by omega
        exact two_maxima_separated_of_weakDeletion_one_middle weak core noIsolated atMost
          (eq ▸ after) z (mem_middle.mp zm) uniq um vm ne hu hv
      · obtain ⟨i, im, j, jm, ij⟩ := Finset.one_lt_card.mp (by omega : 1 < (middle Q).card)
        have atMost : (minima Q).card ≤ 2 := by omega
        exact two_maxima_separated_of_weakDeletion_two_minima_two_middle weak core noIsolated
          atMost few (mem_middle.mp im) (mem_middle.mp jm) ij um vm ne hu hv
    obtain ⟨opens, categorical, covers⟩ := before.1
    choose chart includes using fun y : maxima Q =>
      covers (WithLowerSet.toLowerSet y.val.val)
    have injective : Function.Injective chart := by
      intro y z equal
      apply Classical.byContradiction
      intro neq
      exact separation (mem_maxima.mp y.property) (mem_maxima.mp z.property)
        (fun eq => neq (Subtype.ext eq)) (includes y) (equal.symm ▸ includes z) (categorical (chart y))
    have count := Fintype.card_le_of_injective chart injective
    simp only [Fintype.card_coe, Fintype.card_fin] at count
    exact maxCount.trans count
  · obtain ⟨z, beat⟩ : ∃ y : Q, UpBeat y ∨ DownBeat y := by
      apply Classical.byContradiction
      intro absent
      exact core fun y => not_or.mp (fun hb => absent ⟨y, hb⟩)
    let C := {y : Q // y ≠ z}
    obtain ⟨ordinary, base, reachC⟩ := beatDeletion_ordinary_connected q reachQ beat after
    have one := deletedCard_add_one z
    change Nat.card C + 1 = Nat.card Q at one
    have Csize : Nat.card C ≤ b + 3 := by omega
    by_cases noBeat : NoBeat C
    · have height :=
        heightLEOne_of_noBeat_connected_ordinary_nearMinimum base reachC bLow ordinary Csize noBeat
      obtain ⟨retract, fixed, _⟩ := beatDeletion_orderRetract beat
      let inclusion : C →o Q := ⟨Subtype.val, fun _ _ le => le⟩
      exact ordinary_category_le_of_weakDeletion_heightLEOne_retract x weak reachP inclusion retract
        (fun y => Subtype.ext (fixed y.val y.property)) height
        (beatDeletion_lowerSubdivision_homotopyEquiv beat 0) before after
    obtain ⟨w, second⟩ : ∃ y : C, UpBeat y ∨ DownBeat y := by
      apply Classical.byContradiction
      intro absent
      exact noBeat fun y => not_or.mp (fun hb => absent ⟨y, hb⟩)
    let D := {y : C // y ≠ w}
    obtain ⟨ordD, d, reachD⟩ := beatDeletion_ordinary_connected base reachC second ordinary
    have secondCard := deletedCard_add_one w
    change Nat.card D + 1 = Nat.card C at secondCard
    have lower := connected_ordinary_add_two_le_card D d reachD bLow ordD
    obtain ⟨label⟩ := connected_ordinary_minimum_isomorphic D d reachD bLow (by omega) ordD
    have height : HeightLEOne D := by
      intro i j k ij jk
      exact ((bipartiteLayers _ _).mp (label.strictMono ij)).2
        ((bipartiteLayers _ _).mp (label.strictMono jk)).1
    obtain ⟨r, fixed, _⟩ := beatDeletion_orderRetract beat
    obtain ⟨s, fixed₂, _⟩ := beatDeletion_orderRetract second
    let inclusion : D →o Q := ⟨fun y => y.val.val, fun _ _ le => le⟩
    let retraction : Q →o D := s.comp r
    have fixedFinal (y : D) : retraction (inclusion y) = y := by
      have e₁ : r y.val.val = y.val := Subtype.ext (fixed y.val.val y.val.property)
      have e₂ : s y.val = y := Subtype.ext (fixed₂ y.val y.property)
      change s (r y.val.val) = y
      rw [e₁, e₂]
    obtain ⟨e⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 0
    obtain ⟨f⟩ := beatDeletion_lowerSubdivision_homotopyEquiv second 0
    exact ordinary_category_le_of_weakDeletion_heightLEOne_retract x weak reachP inclusion retraction
      fixedFinal height ⟨e.trans f⟩ before after

/-- A strict ordinary rise to category b requires b+6 source vertices. -/
theorem connected_card_ge_targetOrdinary_add_six_of_weakDeletion_rise
    {P : Type*} [PartialOrder P] [Finite P] (x : P) (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1) {a b : Nat} (bLow : 2 ≤ b)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b) (rise : a < b) :
    b + 6 ≤ Nat.card P := by
  by_contra! small
  have one := deletedCard_add_one x
  exact (not_le.mpr rise) (ordinary_category_le_of_weakDeletion_target_add_four
    x weak connected bLow (by omega) before after)

end FiniteTopology
