module

public import FiniteTopology
public import FiniteTopologyBeatReduction
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSStable
public import FiniteTopologyLSWeakDeletionHeightOneBeatCore
public import FiniteTopologyLSWeakDeletionHighTargetAddFour
public import FiniteTopologyLSWeakDeletionHighTargetRetractMiddle
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionOrdinaryExtremal
public import FiniteTopologyLSWeakDeletionOrdinaryNearMinimum
public import FiniteTopologyObstructionStructure
public import FiniteTopologyOrderComponents
public import FiniteTopologyReviewLSMinimum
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

universe u v

/-- At its four-extra-vertex budget, any order retract of the weak survivor
has ordinary category at most that of the original source. -/
theorem ordinary_category_le_of_weakDeletion_retract_add_four
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    {C : Type v} [PartialOrder C] [Finite C] (diagram : WeakDeletionOrderRetract x C)
    {a b : Nat} (bLow : 2 ≤ b) (budget : Nat.card C ≤ b + 4)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) : b ≤ a := by
  classical
  let Q := {y : P // y ≠ x}
  have reachP := (orderComponentCount_eq_one_iff_connected x).mp connected
  have connectedQ : orderComponentCount Q = 1 :=
    (orderComponentCount_delete_weakPoint x weak).trans connected
  obtain ⟨q⟩ : Nonempty Q := nonempty_delete_weakPoint x weak
  have reachQ := (orderComponentCount_eq_one_iff_connected q).mp connectedQ
  let c : C := diagram.retract q
  have reachC (y : C) : (comparabilitySetoid C).r y c := by
    have h := reachQ (diagram.embed y)
    have path : Relation.ReflTransGen (fun (p q : C) => p ≤ q ∨ q ≤ p)
        (diagram.retract (diagram.embed y)) c :=
      Relation.ReflTransGen.lift diagram.retract
        (fun _ _ h => h.imp (fun h => diagram.retract.monotone h) (fun h => diagram.retract.monotone h)) _ _ h
    exact diagram.fixed y ▸ path
  have heightBound {D : Type v} [PartialOrder D] [Finite D]
      (d : WeakDeletionOrderRetract x D) (height : HeightLEOne D)
      (count : HasOrdinaryCategory (WithLowerSet D) b) : b ≤ a := by
    apply Nat.le_of_not_gt
    intro less
    exact count.2 _ less (hasCategoricalOpenCover_of_weakDeletion_heightLEOne_retract x weak reachP
      d.embed d.retract d.fixed height before.1)
  letI : Fintype C := Fintype.ofFinite C
  letI : Nonempty C := ⟨c⟩
  by_cases core : NoBeat C
  · have lower := connected_ordinary_add_two_le_card C c reachC bLow ordinary
    letI : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have noIsolated := not_isolated_of_connected c reachC
    have minCount := minima_card_ge_two core noIsolated
    have maxCount : b ≤ (maxima C).card := Nat.le_of_not_gt
      fun less => ordinary.2 _ less (hasCategoricalOpenCover_maxima C)
    have total := ObstructionStructure.level_card_sum noIsolated
    rw [← Nat.card_eq_fintype_card] at total
    by_cases h : (middle C).card = 0
    · have height : HeightLEOne C := fun {u v w} uv vw => by
        have hmid : v ∈ middle C :=
          mem_middle.mpr ⟨fun minimum => minimum.not_lt uv, fun maximum => maximum.not_lt vw⟩
        rw [Finset.card_eq_zero.mp h] at hmid
        simp at hmid
      exact heightBound diagram height ordinary
    have positive : 0 < (middle C).card := Nat.pos_of_ne_zero h
    have few : (middle C).card ≤ 2 := by omega
    have separation : ∀ {u v : C}, IsMax u → IsMax v → u ≠ v →
        ∀ {U : Set (WithLowerSet P)}, WithLowerSet.toLowerSet (diagram.toSource u) ∈ U →
          WithLowerSet.toLowerSet (diagram.toSource v) ∈ U → ¬ IsCategoricalOpen U := by
      intro u v um vm ne U hu hv
      by_cases small : (middle C).card ≤ 1
      · obtain ⟨z, zm⟩ := Finset.card_pos.mp positive
        have uniq (y : C) (ym : IsMiddle y) : y = z :=
          Finset.card_le_one.mp small y (mem_middle.mpr ym) z zm
        have enough := (extrema_three_of_middle_singleton core (mem_middle.mp zm) uniq).1
        have eq : b = (maxima C).card := by omega
        exact two_maxima_separated_of_weakDeletion_retract_one_middle diagram weak core noIsolated (by omega)
          (eq ▸ ordinary) z (mem_middle.mp zm) uniq um vm ne hu hv
      · obtain ⟨i, im, j, jm, ij⟩ := Finset.one_lt_card.mp (by omega : 1 < (middle C).card)
        exact two_maxima_separated_of_weakDeletion_retract_two_middle diagram weak core noIsolated
          (by omega) few (mem_middle.mp im) (mem_middle.mp jm) ij um vm ne hu hv
    obtain ⟨opens, categorical, covers⟩ := before.1
    choose chart includes using fun y : maxima C =>
      covers (WithLowerSet.toLowerSet (diagram.toSource y.val))
    have injective : Function.Injective chart := by
      intro y z equal
      apply Classical.byContradiction
      intro neq
      exact separation (mem_maxima.mp y.property) (mem_maxima.mp z.property)
        (fun eq => neq (Subtype.ext eq)) (includes y) (equal.symm ▸ includes z) (categorical (chart y))
    have count := Fintype.card_le_of_injective chart injective
    simp only [Fintype.card_coe, Fintype.card_fin] at count
    exact maxCount.trans count
  · obtain ⟨z, beat⟩ : ∃ y : C, UpBeat y ∨ DownBeat y := by
      apply Classical.byContradiction
      intro absent
      exact core fun y => not_or.mp (fun hb => absent ⟨y, hb⟩)
    let D := {y : C // y ≠ z}
    obtain ⟨ordD, base, reachD⟩ := beatDeletion_ordinary_connected c reachC beat ordinary
    have one := deletedCard_add_one z
    change Nat.card D + 1 = Nat.card C at one
    have Dsize : Nat.card D ≤ b + 3 := by omega
    obtain ⟨r, fixed, _⟩ := beatDeletion_orderRetract beat
    let inclusion : D →o C := ⟨Subtype.val, fun _ _ le => le⟩
    let Ddiagram : WeakDeletionOrderRetract x D := diagram.comp inclusion r (fun d => Subtype.ext (fixed d.val d.property))
    by_cases noBeat : NoBeat D
    · exact heightBound Ddiagram
        (heightLEOne_of_noBeat_connected_ordinary_nearMinimum base reachD bLow ordD Dsize noBeat) ordD
    obtain ⟨w, second⟩ : ∃ y : D, UpBeat y ∨ DownBeat y := by
      apply Classical.byContradiction
      intro absent
      exact noBeat fun y => not_or.mp (fun hb => absent ⟨y, hb⟩)
    let E := {y : D // y ≠ w}
    obtain ⟨ordE, e, reachE⟩ := beatDeletion_ordinary_connected base reachD second ordD
    have secondCard := deletedCard_add_one w
    change Nat.card E + 1 = Nat.card D at secondCard
    have lower := connected_ordinary_add_two_le_card E e reachE bLow ordE
    obtain ⟨label⟩ := connected_ordinary_minimum_isomorphic E e reachE bLow (by omega) ordE
    have height : HeightLEOne E := by
      intro i j k ij jk
      exact ((bipartiteLayers _ _).mp (label.strictMono ij)).2
        ((bipartiteLayers _ _).mp (label.strictMono jk)).1
    obtain ⟨s, fixed₂, _⟩ := beatDeletion_orderRetract second
    let final : E →o D := ⟨Subtype.val, fun _ _ le => le⟩
    let Ediagram : WeakDeletionOrderRetract x E :=
      Ddiagram.comp final s (fun e => Subtype.ext (fixed₂ e.val e.property))
    exact heightBound Ediagram height ordE

/-- Every target order retract of ordinary category b has at least b+5
points when the original ordinary category is smaller. -/
theorem card_ge_retractOrdinary_add_five_of_weakDeletion_rise
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    {C : Type v} [PartialOrder C] [Finite C] (diagram : WeakDeletionOrderRetract x C)
    {a b : Nat} (bLow : 2 ≤ b)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (rise : a < b) :
    b + 5 ≤ Nat.card C := by
  by_contra! tooSmall
  exact (not_le.mpr rise) (ordinary_category_le_of_weakDeletion_retract_add_four
    weak connected diagram bLow (by omega) before ordinary)

/-- A rise at the six-extra-source-vertex boundary has a beat-free survivor. -/
theorem noBeat_target_of_weakDeletion_rise_add_six
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1) {a b : Nat} (bLow : 2 ≤ b)
    (size : Nat.card P ≤ b + 6)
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
  have lower := card_ge_retractOrdinary_add_five_of_weakDeletion_rise
    weak connected diagram bLow before ordinary rise
  have one := deletedCard_add_one x
  have two := deletedCard_add_one t
  change Nat.card Q + 1 = Nat.card P at one
  change Nat.card C + 1 = Nat.card Q at two
  omega

end FiniteTopology
