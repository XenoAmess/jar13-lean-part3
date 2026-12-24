module

public import FiniteTopology
public import FiniteTopologyBeatReduction
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSStable
public import FiniteTopologyLSWeakDeletionHeightOneBeatCore
public import FiniteTopologyLSWeakDeletionHighTargetAddSeven
public import FiniteTopologyLSWeakDeletionHighTargetBoundaryShape
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleThreeMinima
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleTight
public import FiniteTopologyLSWeakDeletionHighTargetRetractBoundary
public import FiniteTopologyLSWeakDeletionHighTargetRetractMiddle
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddle
public import FiniteTopologyLSWeakDeletionHighTargetThreeMinimaTwoMiddle
public import FiniteTopologyLSWeakDeletionOrdinaryExtremal
public import FiniteTopologyObstructionStructure
public import FiniteTopologyOrderComponents
public import FiniteTopologyReviewLSMinimum
public import FiniteTopologySharpRiseElementary
public import FiniteTopologySmallLSComponents
public import FiniteTopologySmallLSCoreReduction
public import FiniteTopologyStructure
public import FiniteTopologyWeakDeletionComponentEquivalence
public import FiniteTopologyWeakPointGraph
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

/-- A retract of a connected survivor is comparability-connected. -/
theorem WeakDeletionOrderRetract.exists_reach {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] (diagram : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (connected : orderComponentCount P = 1) :
    ∃ base : C, ∀ y : C, (comparabilitySetoid C).r y base := by
  let Q := {y : P // y ≠ x}
  have connectedQ : orderComponentCount Q = 1 :=
    (orderComponentCount_delete_weakPoint x weak).trans connected
  obtain ⟨q⟩ : Nonempty Q := nonempty_delete_weakPoint x weak
  have reachQ := (orderComponentCount_eq_one_iff_connected q).mp connectedQ
  refine ⟨diagram.retract q, fun y => ?_⟩
  have lift : Relation.ReflTransGen (fun (p q : C) => p ≤ q ∨ q ≤ p)
      (diagram.retract (diagram.embed y)) (diagram.retract q) :=
    Relation.ReflTransGen.lift diagram.retract
      (fun _ _ h => h.imp (fun h => diagram.retract.monotone h) (fun h => diagram.retract.monotone h)) _ _
      (reachQ (diagram.embed y))
  exact diagram.fixed y ▸ lift

/-- A retract of a weak survivor with ordinary category b ≤ its size minus
five still cannot exceed the source category at the exact b+5 budget. -/
theorem ordinary_category_le_of_weakDeletion_retract_add_five
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    {C : Type v} [PartialOrder C] [Finite C] (diagram : WeakDeletionOrderRetract x C)
    {a b : Nat} (bLow : 2 ≤ b) (budget : Nat.card C ≤ b + 5)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) : b ≤ a := by
  classical
  by_contra! rise
  have minSize := card_ge_retractOrdinary_add_five_of_weakDeletion_rise
    weak connected diagram bLow before ordinary rise
  have core : NoBeat C := by
    intro t
    apply not_or.mp
    intro beat
    let D := {y : C // y ≠ t}
    obtain ⟨e⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 0
    have catD : HasOrdinaryCategory (WithLowerSet D) b := ordinary.of_homotopyEquiv e.symm
    obtain ⟨r, fixed, _⟩ := beatDeletion_orderRetract beat
    let inclusion : D →o C := ⟨Subtype.val, fun _ _ le => le⟩
    let child := diagram.comp inclusion r (fun y => Subtype.ext (fixed y.val y.property))
    have less := card_ge_retractOrdinary_add_five_of_weakDeletion_rise
      weak connected child bLow before catD rise
    have one := deletedCard_add_one t
    change Nat.card D + 1 = Nat.card C at one
    omega
  letI : Fintype C := Fintype.ofFinite C
  obtain ⟨c, reachC⟩ := diagram.exists_reach weak connected
  have allReach (y z : C) : (comparabilitySetoid C).r y z :=
    (comparabilitySetoid C).trans (reachC y) ((comparabilitySetoid C).symm (reachC z))
  letI : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := not_isolated_of_connected c reachC
  have minCount := minima_card_ge_two core noIsolated
  have maxCount : b ≤ (maxima C).card := Nat.le_of_not_gt
    fun less => ordinary.2 _ less (hasCategoricalOpenCover_maxima C)
  have total := ObstructionStructure.level_card_sum noIsolated
  rw [← Nat.card_eq_fintype_card] at total
  have pos : 0 < (middle C).card := by
    apply Nat.pos_of_ne_zero
    intro none
    have height : HeightLEOne C := fun {_ v _} uv vw => by
      have hmid : v ∈ middle C :=
        mem_middle.mpr ⟨fun minimum => minimum.not_lt uv, fun maximum => maximum.not_lt vw⟩
      rw [Finset.card_eq_zero.mp none] at hmid
      simp at hmid
    have sourcePath := (orderComponentCount_eq_one_iff_connected x).mp connected
    exact ordinary.2 _ rise (hasCategoricalOpenCover_of_weakDeletion_heightLEOne_retract
      x weak sourcePath diagram.embed diagram.retract diagram.fixed height before.1)
  have contradiction_of_separation
      (separation : ∀ {u v : C}, IsMax u → IsMax v → u ≠ v →
        ∀ {U : Set (WithLowerSet P)}, WithLowerSet.toLowerSet (diagram.toSource u) ∈ U →
          WithLowerSet.toLowerSet (diagram.toSource v) ∈ U → ¬ IsCategoricalOpen U) : False :=
    (not_le.mpr rise) (maxCount.trans
      (maxima_card_le_of_separating_weakDeletion_charts diagram separation before.1))
  by_cases one : (middle C).card ≤ 1
  · obtain ⟨m, hm⟩ := Finset.card_pos.mp pos
    have only (y : C) (ym : IsMiddle y) : y = m :=
      Finset.card_le_one.mp one y (mem_middle.mpr ym) m hm
    by_cases three : (minima C).card ≤ 3
    · exact ordinary.2 _ rise
        (hasCategoricalOpenCover_of_weakDeletion_retract_one_middle_three_minima
          diagram weak core noIsolated three m (mem_middle.mp hm) only before.1)
    · have tight : b = (maxima C).card := by omega
      exact contradiction_of_separation
        (two_maxima_separated_of_weakDeletion_retract_one_middle_tight diagram weak allReach core
          (tight ▸ ordinary) m (mem_middle.mp hm) only)
  · obtain ⟨i, im, j, jm, ij⟩ := Finset.one_lt_card.mp (by omega : 1 < (middle C).card)
    by_cases two : (middle C).card ≤ 2
    · by_cases twoMin : (minima C).card ≤ 2
      · exact contradiction_of_separation (two_maxima_separated_of_weakDeletion_retract_two_middle
          diagram weak core noIsolated twoMin two (mem_middle.mp im) (mem_middle.mp jm) ij)
      · have tight : b = (maxima C).card := by omega
        exact contradiction_of_separation
          (two_maxima_separated_of_weakDeletion_retract_three_minima_two_middle
            diagram weak core (by omega) two noIsolated (tight ▸ ordinary)
            (mem_middle.mp im) (mem_middle.mp jm) ij)
    · have tight : b = (maxima C).card := by omega
      exact contradiction_of_separation
        (two_maxima_separated_of_weakDeletion_retract_two_minima_three_middle
          diagram weak core noIsolated (by omega) (by omega) (tight ▸ ordinary))

/-- Every order retract of category b at a strict connected weak deletion
rise has at least b+6 points. -/
theorem card_ge_retractOrdinary_add_six_of_weakDeletion_rise
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    {C : Type v} [PartialOrder C] [Finite C] (diagram : WeakDeletionOrderRetract x C)
    {a b : Nat} (bLow : 2 ≤ b)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (rise : a < b) :
    b + 6 ≤ Nat.card C := by
  by_contra! small
  exact (not_le.mpr rise) (ordinary_category_le_of_weakDeletion_retract_add_five
    weak connected diagram bLow (by omega) before ordinary)

/-- The survivor in a rise at the seven-point boundary has no beat point. -/
theorem noBeat_target_of_weakDeletion_rise_add_seven
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1) {a b : Nat} (bLow : 2 ≤ b)
    (size : Nat.card P ≤ b + 7)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b) (rise : a < b) :
    NoBeat {y : P // y ≠ x} := by
  intro t
  apply not_or.mp
  intro beat
  let Q := {y : P // y ≠ x}
  let C := {y : Q // y ≠ t}
  obtain ⟨e⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 0
  have ordinary : HasOrdinaryCategory (WithLowerSet C) b := after.of_homotopyEquiv e.symm
  obtain ⟨r, fixed, _⟩ := beatDeletion_orderRetract beat
  let diagram : WeakDeletionOrderRetract x C :=
    ⟨⟨Subtype.val, fun _ _ h => h⟩, r, fun c => Subtype.ext (fixed c.val c.property)⟩
  have lower := card_ge_retractOrdinary_add_six_of_weakDeletion_rise
    weak connected diagram bLow before ordinary rise
  have one := deletedCard_add_one x
  have two := deletedCard_add_one t
  change Nat.card Q + 1 = Nat.card P at one
  change Nat.card C + 1 = Nat.card Q at two
  omega

end FiniteTopology
