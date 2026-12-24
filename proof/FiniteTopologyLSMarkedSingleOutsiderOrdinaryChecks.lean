module

public import FiniteTopologyLSMarkedSingleOutsiderFirstCover
public import FiniteTopologyLSMarkedThirteenOneSideSixFiveCertificate
public import FiniteTopologyLSMarkedThirteenOneSideFiveSixPositiveShape
import all FiniteTopologyCategoryDepthSupport
import all FiniteTopologyLSMarkedThirteenOneSideFiveSixPositive
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath
open private depthBeatDeletionHomotopyEquiv depthOrdinaryOfHomotopyEquiv from FiniteTopologyCategoryDepthSupport
open private categoryTwo from FiniteTopologyLSMarkedThirteenOneSideFiveSixPositive

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    Fintype (CategoryOrder ord) := inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    DecidableEq (CategoryOrder ord) := inferInstanceAs (DecidableEq (Fin n))

theorem ordinary_of_checked_covers {n a : Nat} {r : Rows} (order : StrictOrder n r)
    (positive : 0 < n) (level : 1 < a) {charts : List CategoricalPiece} (count : charts.length = a)
    (covered : checkCategoricalPieces n r charts = true) {traps : List OrdinaryTwoObstructionChart}
    (blocked : OrdinaryTwoObstructionChart.checkCoverObstruction n r (a-1) traps = true) :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder order)) a := by
  have enough : HasCategoricalOpenCover (WithLowerSet (CategoryOrder order)) a :=
    count ▸ checkCategoricalPieces_sound order covered
  have obstruction := OrdinaryTwoObstructionChart.not_hasCategoricalOpenCover_of_check (order := order) blocked
  refine ⟨enough,?_⟩
  intro degree smaller covered
  obtain ⟨charts,categorical,full⟩ := covered
  let x : CategoryOrder order := (⟨0,positive⟩ : Fin n)
  obtain ⟨point,_⟩ := full (WithLowerSet.toLowerSet x)
  have nonzero : 0 < degree := Nat.zero_lt_of_lt point.isLt
  have room : degree ≤ a - 1 := by omega
  let extend (i : Fin (a-1)) : Fin degree :=
    if h : i.val < degree then ⟨i.val,h⟩ else ⟨0,nonzero⟩
  apply obstruction
  refine ⟨charts ∘ extend,fun i => categorical (extend i),?_⟩
  intro p
  obtain ⟨j,found⟩ := full p
  exact ⟨⟨j,j.isLt.trans_le room⟩,by simpa [Function.comp_def,extend,j.isLt] using found⟩

theorem reduceRows_ordinary_sound {n m : Nat} {r clean : Rows}
    (order : StrictOrder n r) {trace : List Nat}
    (computed : reduceRows n r trace = some (m,clean)) :
    ∃ reduced : StrictOrder m clean, ∀ a,
      HasOrdinaryCategory (WithLowerSet (CategoryOrder order)) a ↔
        HasOrdinaryCategory (WithLowerSet (CategoryOrder reduced)) a := by
  induction trace generalizing n r with
  | nil =>
    have exactResult : n = m ∧ r = clean := by simpa [reduceRows] using computed
    obtain ⟨rfl,rfl⟩ := exactResult
    exact ⟨order,fun _ => Iff.rfl⟩
  | cons pointer rest ih =>
    cases n with
    | zero => simp [reduceRows] at computed
    | succ n =>
      by_cases legal : pointer < n+1
      · by_cases checked : beatWithin r (List.range (n+1)) pointer = true
        · let mark : Fin (n+1) := ⟨pointer,legal⟩
          let point : CategoryOrder order := mark
          let deleted := deletionOrder order mark
          have actualBeat := (beatWithin_full_iff order point).mp checked
          let after := cutIso (order := order) (p := mark) (x := point)
            (OrderIso.refl (CategoryOrder order)) rfl
          obtain ⟨h⟩ := depthBeatDeletionHomotopyEquiv actualBeat 0
          have restChecked : reduceRows n (deletionRows r mark) rest = some (m,clean) := by
            simpa only [reduceRows,dite_eq_left legal,checked,Bool.true_eq,ite_true,mark] using computed
          obtain ⟨reduced,exactRest⟩ := ih deleted restChecked
          refine ⟨reduced,fun a => (?_ : HasOrdinaryCategory (WithLowerSet (CategoryOrder order)) a ↔
            HasOrdinaryCategory (WithLowerSet (CategoryOrder deleted)) a).trans (exactRest a)⟩
          exact ⟨fun profile =>
              (depthOrdinaryOfHomotopyEquiv profile h.symm).of_homeomorph (lowerSetHomeomorph after),
            fun profile => depthOrdinaryOfHomotopyEquiv
              (profile.of_homeomorph (lowerSetHomeomorph after.symm)) h⟩
        · simp [reduceRows,legal,checked] at computed
      · simp [reduceRows,legal] at computed

theorem singletonOutsiderCard_sound {r : Rows} (order : StrictOrder 13 r) (p : Fin 13)
    (count : ((Finset.univ : Finset (Fin 13)).filter (outsiderPredicate r p)).card = 1) :
    Nat.card {x : (ofRows order p).Point // ¬ x ≤ (ofRows order p).mark ∧ ¬ (ofRows order p).mark ≤ x} = 1 := by
  change Nat.card {x : Fin 13 // outsiderPredicate r p x} = 1
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,count]

private theorem depth_profile_of_first_cover {P : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [Nonempty P] {a : Nat} (least : 2 ≤ a)
    (ordinary : HasOrdinaryCategory (WithLowerSet P) a)
    (cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (obstruction : ¬ ContractibleSpace (OrderRealization P)) :
    OrderCategoryDepthAt P 2 2 a (if a = 2 then 0 else 1) := by
  classical
  have weak := categoryTwo cover.orderRealization_of_iteratedSubdivision obstruction
  have stable := hasStableCategory_two_of_cover P
    (not_contractible_of_ordinary_category_gt_one (by omega) ordinary) cover
  have upper : Nat.find stable.1 ≤ 1 := Nat.find_min' stable.1 ⟨cover,stable.2 1⟩
  refine ⟨ordinary,weak,stable,?_⟩
  change Nat.find stable.1 = _
  by_cases two : a = 2
  · subst a
    exact Nat.eq_zero_of_le_zero (Nat.find_min' stable.1 (show HasOrdinaryCategory
      (WithLowerSet (IteratedSubdivision P 0)) 2 from ordinary))
  have nonzero : Nat.find stable.1 ≠ 0 := by
    intro zero
    have attained := Nat.find_spec stable.1
    rw [zero] at attained
    exact ordinary.2 2 (by omega) attained.1
  simpa only [ite_eq_right two] using (show Nat.find stable.1 = 1 by omega)

theorem actual_single_outsider_profile_of_ordinary {r : Rows} (order : StrictOrder 13 r) (p : Fin 13)
    {a b : Nat} (left : 2 ≤ a) (right : 2 ≤ b) (different : a ≠ b)
    (connected : rowConnectivityCheck 13 r = true)
    (weak : greedyWeakCheck r (List.range 13) p = true)
    (one : ((Finset.univ : Finset (Fin 13)).filter (outsiderPredicate r p)).card = 1)
    (before : HasOrdinaryCategory (WithLowerSet (CategoryOrder order)) a)
    (after : HasOrdinaryCategory (WithLowerSet (CategoryOrder (deletionOrder order p))) b)
    {sourceObstruction targetObstruction : Option HomologyObstruction}
    (sourceCheck : obstructionCheck 13 r sourceObstruction = true)
    (targetCheck : obstructionCheck 12 (deletionRows r p) targetObstruction = true) :
    HasAtlasProfile (ofRows order p) a (if a=2 then 0 else 1) b (if b=2 then 0 else 1) := by
  classical
  let M := ofRows order p
  let _ : Finite M.Point := inferInstanceAs (Finite (Fin 13))
  let _ : Nonempty (CategoryOrder order) := ⟨(0 : Fin 13)⟩
  let _ : Nonempty (CategoryOrder (deletionOrder order p)) := ⟨(0 : Fin 12)⟩
  have markedWeak : IsWeakPoint M.mark := (weakWithin_iff_isWeakPoint order p).mp
    ((greedyWeakCheck_iff order List.nodup_range (fun _ => List.mem_range.mp) p).mp weak)
  obtain ⟨sourceCover,targetCover⟩ := single_outsider_first_covers_of_weak_point M markedWeak
    (singletonOutsiderCard_sound order p one)
  let point : CategoryOrder order := p
  let cut := cutIso (order := order) (p := p) (x := point) (OrderIso.refl (CategoryOrder order)) rfl
  have targetCover' := targetCover.of_homeomorph (lowerSetHomeomorph (iteratedSubdivision_congr cut 1))
  apply profile_of_marked_row_ends order p (fun equal => different (congrArg Prod.fst equal)) connected weak
  · exact depth_profile_of_first_cover left before sourceCover (obstructionCheck_sound order (by decide) sourceCheck)
  · exact depth_profile_of_first_cover right after targetCover'
      (obstructionCheck_sound (deletionOrder order p) (by decide) targetCheck)

#print axioms ordinary_of_checked_covers
#print axioms reduceRows_ordinary_sound
#print axioms actual_single_outsider_profile_of_ordinary

end FiniteTopology.MarkedOrder.ThirteenOneSide