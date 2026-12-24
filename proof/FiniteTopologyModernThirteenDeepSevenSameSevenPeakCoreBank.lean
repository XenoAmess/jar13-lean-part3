module

public import FiniteTopologyModernThirteenDeepSevenSameSparseCoreBank

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open Topology ObstructionStructure DeepSevenMaximalAttachments
open DeepEightScreen

set_option maxHeartbeats 0
set_option linter.style.haveILetI false

def twoLabels {k : Nat} (a b : Fin k) (different : a ≠ b) : Fin 2 ↪ Fin k :=
  ⟨![a,b],by
    intro x y equal
    fin_cases x <;> fin_cases y <;> simp [different,different.symm] at equal ⊢⟩

def pairMasksAllowed (n : Nat) (base : Rows) (a b : Nat) : Bool :=
  !(checkedPairUnion (n+2) (maximalAttachmentRows n 2 base ![a,b])
    (finSumFinEquiv (Sum.inr (0 : Fin 2))) (finSumFinEquiv (Sum.inr (1 : Fin 2))))

theorem pairMasksAllowed_of_ordinary {n k : Nat} {base : Rows} {upper : Fin k → Nat}
    (ord : StrictOrder (n+k) (maximalAttachmentRows n k base upper)) (a b : Fin k) (different : a ≠ b)
    (count : (@maxima (CategoryOrder ord) (inferInstanceAs (Fintype (Fin (n+k)))) _).card = 7)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 7) :
    pairMasksAllowed n base (upper a) (upper b) = true := by
  letI : Fintype (CategoryOrder ord) := inferInstanceAs (Fintype (Fin (n+k)))
  have falseCheck := paired_attachment_masks_check_false ord (twoLabels a b different) count ordinary
  have same : upper ∘ twoLabels a b different = ![upper a,upper b] := by
    funext i
    fin_cases i <;> rfl
  simpa only [pairedAttachmentMasksCheck,choiceRows,same,pairMasksAllowed,falseCheck,Bool.not_false]
    using congrArg Bool.not falseCheck

/-- Generate a sorted maximal layer while rejecting incompatible pairs immediately. -/
def permittedUpperLists (compatible : Nat → Nat → Bool) (choices : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => choices.flatMap fun a =>
    (permittedUpperLists compatible (choices.filter (fun b => decide (a ≤ b) && compatible a b)) n).map
      (fun xs => a :: xs)

theorem permittedUpperLists_complete {compatible : Nat → Nat → Bool} {choices xs : List Nat}
    (present : ∀ x ∈ xs, x ∈ choices) (sorted : xs.Pairwise (· ≤ ·))
    (allowed : xs.Pairwise (fun a b => compatible a b = true)) :
    xs ∈ permittedUpperLists compatible choices xs.length := by
  induction xs generalizing choices with
  | nil => simp [permittedUpperLists]
  | cons a tail ih =>
    simp only [List.length_cons,permittedUpperLists]
    have following := List.pairwise_cons.mp sorted
    have compatibleFollowing := List.pairwise_cons.mp allowed
    have small (b) (listed : b ∈ tail) :
        b ∈ choices.filter (fun b => decide (a ≤ b) && compatible a b) :=
      List.mem_filter.mpr ⟨present b (List.mem_cons_of_mem a listed),
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true (following.1 b listed),compatibleFollowing.1 b listed⟩⟩
    exact List.mem_flatMap.mpr ⟨a,present a (List.mem_cons_self),
      List.mem_map.mpr ⟨tail,ih small following.2 compatibleFollowing.2,rfl⟩⟩

def sevenPeakCoreBank (n : Nat) : List Rows :=
  (sparseBaseWords n).flatMap fun low =>
    let base := triangularRows n (maskAt low)
    let choices := (List.range (2 ^ n)).filter (upperChoice n base)
    (permittedUpperLists (pairMasksAllowed n base) choices 7).map fun top =>
      maximalAttachmentRows n 7 base (maskAt top)

private theorem cardinal_maxima_congr {P Q : Type*} [Fintype P] [Fintype Q] [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : (maxima P).card = (maxima Q).card := by
  rw [← Fintype.card_coe,← Fintype.card_coe]
  apply Fintype.card_congr (Equiv.subtypeEquiv e.toEquiv ?_)
  intro x
  rw [mem_maxima,mem_maxima]
  change IsMax x ↔ IsMax (e x)
  rw [isMax_iff_forall_not_lt,isMax_iff_forall_not_lt]
  constructor
  · intro top y
    rw [← e.apply_symm_apply y,e.lt_iff_lt]
    exact top _
  · intro top y below
    exact top (e y) (e.lt_iff_lt.mpr below)

theorem sevenPeakCoreBank_complete (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P]
    {n : Nat} (size : Fintype.card P = n+7) (topCount : (maxima P).card = 7)
    (connected : orderComponentCount P = 1) (clean : NoBeat P)
    (profile : OrderCategoryDepthAt P 2 2 7 2) :
    ∃ r ∈ sevenPeakCoreBank n, ∃ ord : StrictOrder (n+7) r, Nonempty (CategoryOrder ord ≃o P) := by
  classical
  obtain ⟨lower,bounded,baseOrder,noDown,upper,valid,ord,⟨iso⟩⟩ :=
    sparse_core_coordinates P size topCount (by omega) connected clean
  letI : Fintype (CategoryOrder ord) := inferInstanceAs (Fintype (Fin (n+7)))
  have count := (cardinal_maxima_congr iso).trans topCount
  letI : DecidableEq (CategoryOrder ord) := inferInstanceAs (DecidableEq (Fin (n+7)))
  have ordinary' := (profile.of_orderIso iso).1
  have baseSame : triangularRows n (maskAt (List.ofFn lower)) = triangularRows n lower :=
    congrArg (triangularRows n) (funext (maskAt_ofFn lower))
  refine ⟨_,List.mem_flatMap.mpr ⟨List.ofFn lower,List.mem_filter.mpr
      ⟨baseWords_complete lower bounded,?_⟩,?_⟩,ord,⟨iso⟩⟩
  · simpa only [baseSame,Bool.and_eq_true] using And.intro (baseValid_of_strict baseOrder) noDown
  · simp only [baseSame]
    apply List.mem_map.mpr
    refine ⟨List.ofFn upper,?_,congrArg (maximalAttachmentRows n 7 (triangularRows n lower))
      (funext (maskAt_ofFn upper))⟩
    have sorted : (List.ofFn upper).Pairwise (· ≤ ·) := by
      refine List.pairwise_iff_getElem.mpr ?_
      intro i j hi hj ordered
      simp only [List.getElem_ofFn]
      exact valid.sorted (show i ≤ j from Nat.le_of_lt ordered)
    have allowed : (List.ofFn upper).Pairwise
        (fun a b => pairMasksAllowed n (triangularRows n lower) a b = true) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj order
      simp only [List.getElem_ofFn]
      exact pairMasksAllowed_of_ordinary ord _ _ (fun same =>
        (Nat.ne_of_lt order) (congrArg Fin.val same)) count ordinary'
    have choices (value : Nat) (listed : value ∈ List.ofFn upper) :
        value ∈ (List.range (2 ^ n)).filter (upperChoice n (triangularRows n lower)) := by
      obtain ⟨t,rfl⟩ := List.mem_ofFn.mp listed
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (valid.bounded t), ?_⟩
      simp only [upperChoice, Bool.and_eq_true, bne_iff_ne]
      exact ⟨⟨valid.nonempty t,valid.ideal t⟩,
        List.all_eq_true.mpr fun i _ => bne_iff_ne.mpr (valid.nonprincipal t i)⟩
    simpa only [List.length_ofFn] using permittedUpperLists_complete choices sorted allowed

#print axioms pairMasksAllowed_of_ordinary
#print axioms permittedUpperLists_complete
#print axioms sevenPeakCoreBank_complete

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
