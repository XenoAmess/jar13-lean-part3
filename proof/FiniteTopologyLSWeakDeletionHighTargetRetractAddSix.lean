module

public import FiniteTopologyLSWeakDeletionHighTargetAddEight
public import FiniteTopologySharpRiseElementary

@[expose] public section

/-! A connected weak deletion cannot raise ordinary category over a small
order retract of its survivor. -/

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

/-- At tight category, three minima and three middle points do not
allow a source categorical chart to combine two target maxima. -/
theorem maxima_card_le_sourceOrdinary_of_weakDeletion_three_minima_three_middle_tight
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ z : C, ¬ (IsMin z ∧ IsMax z))
    (minimaSmall : (minima C).card ≤ 3) (middleSmall : (middle C).card ≤ 3)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a : Nat} (before : HasCategoricalOpenCover (WithLowerSet P) a) :
    (maxima C).card ≤ a := by
  classical
  by_cases comparable : ∃ i j : C, IsMiddle i ∧ IsMiddle j ∧ i < j
  · obtain ⟨i, j, im, jm, ij⟩ := comparable
    exact maxima_card_le_sourceOrdinary_of_weakDeletion_three_middle_comparable_tight
      d weak core noIsolated minimaSmall middleSmall im jm ij ordinary before
  have anti {i j : C} (im : IsMiddle i) (jm : IsMiddle j) (ij : i < j) : False :=
    comparable ⟨i,j,im,jm,ij⟩
  have separates {r s : C} (rm : IsMax r) (sm : IsMax s) (rs : r ≠ s)
      {U : Set (WithLowerSet P)} (hr : WithLowerSet.toLowerSet (d.toSource r) ∈ U)
      (hs : WithLowerSet.toLowerSet (d.toSource s) ∈ U) : ¬ IsCategoricalOpen U := by
    by_cases twoShared : ∃ i j : C, IsMiddle i ∧ IsMiddle j ∧ i ≠ j ∧
        i < r ∧ i < s ∧ j < r ∧ j < s
    · obtain ⟨i,j,im,jm,ij,ir,is,jr,js⟩ := twoShared
      exact two_maxima_separated_of_shared_middle_antichain_pair d weak core minimaSmall anti
        ordinary rm sm rs im jm ij ir is jr js hr hs
    · have only {i j : C} (im : IsMiddle i) (ir : i < r) (is : i < s) (jm : IsMiddle j)
          (jr : j < r) (js : j < s) : i = j :=
        Classical.byContradiction (fun ne => twoShared ⟨i,j,im,jm,ne,ir,is,jr,js⟩)
      exact two_maxima_separated_of_weakDeletion_three_middle_at_most_one_shared d weak core
        noIsolated minimaSmall middleSmall anti ordinary rm sm rs (fun {_ _} => only) hr hs
  exact maxima_card_le_of_separating_weakDeletion_charts d (fun {_ _} => separates) before

/-- An order retract of the weak survivor with ordinary category b and at
most b+6 points cannot have greater ordinary category than the source. -/
theorem ordinary_category_le_of_weakDeletion_retract_add_six
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    {C : Type v} [PartialOrder C] [Finite C] (d : WeakDeletionOrderRetract x C)
    {a b : Nat} (bLow : 2 ≤ b) (budget : Nat.card C ≤ b + 6)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) : b ≤ a := by
  classical
  by_contra! rise
  have cardMin := card_ge_retractOrdinary_add_six_of_weakDeletion_rise
    weak connected d bLow before ordinary rise
  have core : NoBeat C := by
    intro t
    apply not_or.mp
    intro beat
    let D := {y : C // y ≠ t}
    obtain ⟨e⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 0
    have catD : HasOrdinaryCategory (WithLowerSet D) b := ordinary.of_homotopyEquiv e.symm
    obtain ⟨r,fixed,_⟩ := beatDeletion_orderRetract beat
    let incl : D →o C := ⟨Subtype.val, fun _ _ le => le⟩
    let child := d.comp incl r (fun z => Subtype.ext (fixed z.val z.property))
    have lower := card_ge_retractOrdinary_add_six_of_weakDeletion_rise
      weak connected child bLow before catD rise
    have one := deletedCard_add_one t
    change Nat.card D + 1 = Nat.card C at one
    omega
  letI : Fintype C := Fintype.ofFinite C
  obtain ⟨p,path⟩ := d.exists_reach weak connected
  have paths (r s : C) : (comparabilitySetoid C).r r s :=
    (comparabilitySetoid C).trans (path r) ((comparabilitySetoid C).symm (path s))
  letI : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := not_isolated_of_connected p path
  have minimaLow : 2 ≤ (minima C).card := minima_card_ge_two core noIsolated
  have maximaLow : b ≤ (maxima C).card := Nat.le_of_not_gt
    fun less => ordinary.2 _ less (hasCategoricalOpenCover_maxima C)
  have partition := ObstructionStructure.level_card_sum noIsolated
  rw [← Nat.card_eq_fintype_card] at partition
  have midPos : 0 < (middle C).card := by
    apply Nat.pos_of_ne_zero
    intro none
    have height : HeightLEOne C := fun {_ v _} uv vw => by
      have hmid : v ∈ middle C :=
        mem_middle.mpr ⟨fun minimum => minimum.not_lt uv, fun maximum => maximum.not_lt vw⟩
      rw [Finset.card_eq_zero.mp none] at hmid
      simp at hmid
    have sourcePath := (orderComponentCount_eq_one_iff_connected x).mp connected
    exact ordinary.2 _ rise (hasCategoricalOpenCover_of_weakDeletion_heightLEOne_retract
      x weak sourcePath d.embed d.retract d.fixed height before.1)
  by_cases one : (middle C).card ≤ 1
  · obtain ⟨m,hm⟩ := Finset.card_pos.mp midPos
    have only (z : C) (zm : IsMiddle z) : z = m :=
      Finset.card_le_one.mp one z (mem_middle.mpr zm) m hm
    exact ordinary.2 _ rise (d.hasCategoricalOpenCover_of_unique_middle weak p path m only before.1)
  by_cases two : (middle C).card ≤ 2
  · obtain ⟨i,im,j,jm,ij⟩ := Finset.one_lt_card.mp (by omega : 1 < (middle C).card)
    by_cases minThree : (minima C).card ≤ 3
    · exact ordinary.2 _ rise (d.hasCategoricalOpenCover_of_three_minima_two_middle
        weak core minThree two noIsolated (mem_middle.mp im) (mem_middle.mp jm) ij before.1)
    · have tight : b = (maxima C).card := by omega
      have lower := maxima_card_le_of_separating_weakDeletion_charts d
        (d.two_maxima_separated_of_two_middle_tight weak core paths two (tight ▸ ordinary)
          (mem_middle.mp im) (mem_middle.mp jm) ij) before.1
      omega
  by_cases minTwo : (minima C).card ≤ 2
  · by_cases midThree : (middle C).card ≤ 3
    · exact ordinary.2 _ rise
        (d.hasCategoricalOpenCover_of_two_minima_three_middle weak core noIsolated
          minTwo midThree p before.1)
    · have tight : b = (maxima C).card := by omega
      have lower := maxima_card_le_sourceOrdinary_of_weakDeletion_two_minima_four_middle_tight
        d weak core noIsolated minTwo (by omega) (tight ▸ ordinary) before.1
      omega
  · have tight : b = (maxima C).card := by omega
    have lower := maxima_card_le_sourceOrdinary_of_weakDeletion_three_minima_three_middle_tight
      d weak core noIsolated (by omega) (by omega) (tight ▸ ordinary) before.1
    omega

/-- A strict rise to b requires every order retract of the survivor having
ordinary category b to contain at least b+7 points. -/
theorem card_ge_retractOrdinary_add_seven_of_weakDeletion_rise
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1)
    {C : Type v} [PartialOrder C] [Finite C] (d : WeakDeletionOrderRetract x C)
    {a b : Nat} (bLow : 2 ≤ b)
    (before : HasOrdinaryCategory (WithLowerSet P) a)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (rise : a < b) :
    b + 7 ≤ Nat.card C := by
  by_contra! small
  exact (not_le.mpr rise) (ordinary_category_le_of_weakDeletion_retract_add_six
    weak connected d bLow (by omega) before ordinary)

/-- At the sharp source-size budget b+8, a strict ordinary rise to b has
a beat-free survivor. -/
theorem noBeat_target_of_weakDeletion_rise_add_eight
    {P : Type u} [PartialOrder P] [Finite P] {x : P} (weak : IsWeakPoint x)
    (connected : orderComponentCount P = 1) {a b : Nat} (bLow : 2 ≤ b)
    (size : Nat.card P ≤ b + 8) (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {y : P // y ≠ x}) b) (rise : a < b) :
    NoBeat {y : P // y ≠ x} := by
  intro t
  apply not_or.mp
  intro beat
  let Q := {y : P // y ≠ x}
  let C := {y : Q // y ≠ t}
  obtain ⟨e⟩ := beatDeletion_lowerSubdivision_homotopyEquiv beat 0
  have ordinary : HasOrdinaryCategory (WithLowerSet C) b := after.of_homotopyEquiv e.symm
  obtain ⟨r,fixed,_⟩ := beatDeletion_orderRetract beat
  let d : WeakDeletionOrderRetract x C :=
    ⟨⟨Subtype.val,fun _ _ h => h⟩,r,fun c => Subtype.ext (fixed c.val c.property)⟩
  have lower := card_ge_retractOrdinary_add_seven_of_weakDeletion_rise
    weak connected d bLow before ordinary rise
  have one := deletedCard_add_one x
  have two := deletedCard_add_one t
  change Nat.card Q + 1 = Nat.card P at one
  change Nat.card C + 1 = Nat.card Q at two
  omega

#print axioms maxima_card_le_sourceOrdinary_of_weakDeletion_three_minima_three_middle_tight
#print axioms ordinary_category_le_of_weakDeletion_retract_add_six
#print axioms card_ge_retractOrdinary_add_seven_of_weakDeletion_rise
#print axioms noBeat_target_of_weakDeletion_rise_add_eight

end FiniteTopology
