module

public import FiniteTopologyModernSevenSingleMiddleStarTest
public import FiniteTopologyModernTwelveDeepSevenSplitCenters

@[expose] public section

set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

open Topology ObstructionStructure DeepSevenMaximalAttachments

private theorem starCheck_of_labels {P : Type*} [PartialOrder P]
    (labels : Fin 12 ≃ P) (adj : Fin 12 → Fin 12 → Bool) (mark : Fin 12)
    (cmp : ∀ a b, adj a b = true ↔ labels a < labels b)
    (links : SplitsStrictLower (labels mark) (labels middleCenters.1) (labels middleCenters.2)) :
    starCheck adj mark = true := by
  obtain ⟨ay,zy,ab,ba,cover,shared⟩ := links
  refine starCheck_of_comparisons ((cmp _ _).mpr ay) ((cmp _ _).mpr zy)
    (fun h => ab ((cmp _ _).mp h).le) (fun h => ba ((cmp _ _).mp h).le) ?_ ?_
  · intro x low
    rcases cover (labels x) ((cmp _ _).mp low) with a | b
    · rcases lt_or_eq_of_le a with lt | eq
      · exact Or.inr (Or.inr (Or.inl ((cmp _ _).mpr lt)))
      · exact Or.inl (labels.injective eq)
    · rcases lt_or_eq_of_le b with lt | eq
      · exact Or.inr (Or.inr (Or.inr ((cmp _ _).mpr lt)))
      · exact Or.inr (Or.inl (labels.injective eq))
  · obtain ⟨p,both,unique⟩ := shared
    let j := labels.symm p
    have atJ : labels j = p := labels.apply_symm_apply p
    refine ⟨j,⟨(cmp _ _).mpr (atJ.symm ▸ both.1),(cmp _ _).mpr (atJ.symm ▸ both.2)⟩,?_⟩
    intro q tested
    exact labels.injective ((unique _ ⟨(cmp _ _).mp tested.1,(cmp _ _).mp tested.2⟩).trans atJ.symm)

/-- Every actual source with a beat-free one-deletion parent has a verified
one-middle parent encoding and a checked two-star insertion. -/
theorem same_seven_one_beat_rows (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) (actual : HasAtlasProfile M 7 2 7 1) (y : M.Point)
    (beat : UpBeat y ∨ DownBeat y) (clean : NoBeat {p : M.Point // p ≠ y}) :
    ∃ masks : List Nat, masks ∈ maskMultisets singleMiddlePeaks 7 0 ∧
      oneMiddleParentAdmissible masks = true ∧
      ∃ input : MiddleInsertion, input ∈ oneMiddleInputs (oneMiddleParent masks) ∧
        ∃ ord : StrictOrder 12 (appendDownUp 11 (oneMiddleParent masks) input.d),
          HasAtlasProfile (ofRows ord input.mark.castSucc) 7 2 7 1 := by
  classical
  let P := M.Point
  let Q := {p : P // p ≠ y}
  letI : Fintype P := Fintype.ofFinite _
  have levels := twelve_deep_seven_one_beat_parent_levels M size actual y beat clean
  have nQ : Fintype.card Q = 11 := by
    have count : Nat.card Q + 1 = Nat.card P := deleteNatCard_add_one y
    rw [Nat.card_eq_fintype_card (α := Q),size] at count
    omega
  have dominated : BeatDominatedBy y M.mark := by
    obtain ⟨w,wBeat⟩ : ∃ d, BeatDominatedBy y d := by
      rcases beat with ⟨w,h⟩ | ⟨w,h⟩
      · exact ⟨w,Or.inl h⟩
      · exact ⟨w,Or.inr h⟩
    exact twelve_seven_two_beat_dominated_by_mark M size actual wBeat ▸ wBeat
  have noMarkBeat := actual.mark_nonbeat M
  have profile := actual
  obtain ⟨_,_,connected,ends⟩ := profile
  have connQ : orderComponentCount Q = 1 := (orderComponentCount_beatFold beat).symm.trans connected
  obtain ⟨covers, admissible, ⟨s,t,st,hs,ht⟩, old, ⟨original⟩⟩ :=
    eleven_one_middle_parent_rows Q nQ connQ clean levels
  let masks := List.ofFn covers
  have getMask (i : Fin 7) : masks[i.val]?.getD 0 = covers i := by
    have bound : i.val < masks.length := by simpa only [masks,List.length_ofFn] using i.isLt
    rw [List.getElem?_eq_getElem bound]
    change (List.ofFn covers)[i.val] = covers i
    simp only [List.getElem_ofFn]
  let rows := oneMiddleParent masks
  have eqRows : rows = maximalAttachmentRows 4 7 (singleMiddleBase false) covers := by
    unfold rows oneMiddleParent
    rw [show (fun i : Fin 7 => masks[i.val]?.getD 0) = covers from funext getMask]
  obtain ⟨ord,⟨base⟩⟩ : ∃ ord : StrictOrder 11 rows, Nonempty (CategoryOrder ord ≃o Q) := by
    rw [eqRows]
    exact ⟨old,⟨original⟩⟩
  have cleanRows := (noBeat_orderIso_iff base).mpr clean
  have accepted : oneMiddleParentAdmissible masks = true := by
    apply Bool.and_eq_true_iff.mpr
    exact ⟨decide_eq_true ⟨s,t,st,(getMask s).trans hs,(getMask t).trans ht⟩,
      parentCleanCheck_of_noBeat ord cleanRows⟩
  let z : Q := base (show CategoryOrder ord from (3 : Fin 11))
  have baseRel (a b : Fin 4 ⊕ Fin 7) : strict rows (finSumFinEquiv a : Fin 11)
      (finSumFinEquiv b : Fin 11) = maximalAttachmentRelation (singleMiddleBase false) covers a b := by
    rw [eqRows]
    exact strict_maximalAttachmentRows _ _ a b
  have lt0 : base (show CategoryOrder ord from (0 : Fin 11)) < z := by
    apply base.lt_iff_lt.mpr
    exact (baseRel (.inl 0) (.inl 3)).trans (by rfl)
  have lts : z < base (show CategoryOrder ord from finSumFinEquiv (Sum.inr s : Fin 4 ⊕ Fin 7)) := by
    apply base.lt_iff_lt.mpr
    refine (baseRel (.inl 3) (.inr s)).trans ?_
    change (covers s).testBit 3 = true
    rw [hs]; rfl
  have mid : IsMiddle z := ⟨fun h => h.not_lt lt0,fun h => h.not_lt lts⟩
  have midCount : (middle Q).card = 1 :=
    congrArg (fun t : Nat × Nat × Nat => t.2.2) levels
  have atMost : (middle Q).card ≤ 1 := midCount.le
  have only (u : Q) (mu : IsMiddle u) : u = z :=
    Finset.card_le_one.mp atMost u (mem_middle.mpr mu) z (mem_middle.mpr mid)
  have hasPin : M.mark ≠ y := by
    rcases dominated with ⟨h,_⟩ | ⟨h,_⟩
    · exact h.ne.symm
    · exact h.ne
  let m : Fin 11 := base.symm ⟨M.mark,hasPin⟩
  have mBase : (base m).val = M.mark := congrArg Subtype.val (base.apply_symm_apply _)
  let restored := encodePinnedDownUp ord y base
  let input : MiddleInsertion := ⟨m,restored.descriptor⟩
  have member := restored.mem_beatInsertionDescriptorsAt m (mBase.symm ▸ dominated)
  let labels : Fin 12 ≃ P := restored.iso.toEquiv
  have markFix : labels m.castSucc = M.mark := (restored.old m).trans mBase
  have atY : labels middleCenters.1 = y := restored.last
  have atZ : labels middleCenters.2 = z.val := restored.old 3
  have cmp (i j : Fin 12) : strict (appendDownUp 11 rows restored.descriptor) i j = true ↔
      labels i < labels j := restored.iso.lt_iff_lt.symm
  have rawPassed : input.starCheck rows = true := by
    apply Bool.or_eq_true_iff.mpr
    rcases ends.holds.1 with lower | upper
    · left
      apply starCheck_of_labels labels _ _ cmp
      rw [markFix,atY,atZ]
      exact lower_link_after_dominated_insertion_is_two_stars z only dominated
        (fun down => noMarkBeat (Or.inr down)) lower
    · right
      let P' := Pᵒᵈ
      let x' : P' := OrderDual.toDual M.mark
      let y' : P' := OrderDual.toDual y
      let z' : {p : P' // p ≠ y'} := ⟨OrderDual.toDual z.val,z.property⟩
      have unique (u : {p : P' // p ≠ y'}) (hm : IsMiddle u) : u = z' :=
        Subtype.ext (congrArg Subtype.val (only ⟨OrderDual.ofDual u.val,u.property⟩ hm.symm))
      have gone : SplitsStrictLower x' y' z'.val :=
        lower_link_after_dominated_insertion_is_two_stars z' unique dominated.symm
          (fun up => noMarkBeat (Or.inl up))
          ((contractible_upperSet_orderDual_iff {p : P // M.mark < p}).mpr upper)
      let labels' : Fin 12 ≃ P' := labels
      have reversed (i j : Fin 12) :
          strict (appendDownUp 11 rows restored.descriptor) j i = true ↔ labels' i < labels' j := cmp j i
      apply starCheck_of_labels labels' _ _ reversed
      rw [show labels' m.castSucc = x' from markFix,
        show labels' middleCenters.1 = y' from atY,
        show labels' middleCenters.2 = z'.val from atZ]
      exact gone
  have inInputs := input.mem_oneMiddleInputs member rawPassed
  letI : Finite ((ofRows restored.order m.castSucc).Point) := inferInstanceAs (Finite (Fin 12))
  refine ⟨masks,admissible,accepted,input,inInputs,restored.order,?_⟩
  exact actual.of_orderIso restored.iso.symm (restored.iso.symm_apply_eq.mpr markFix.symm)

#print axioms same_seven_one_beat_rows

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
