module

public import FiniteTopologyModernSevenMaximalAttachments
public import Mathlib.Order.Extension.Linear
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open ObstructionStructure DeepSevenMaximalAttachments

set_option linter.style.haveILetI false
set_option maxHeartbeats 0

/-- The coordinate of a vertex is the mask of its strict predecessors. -/
def triangularRows (n : Nat) (lower : Fin n → Nat) : Rows :=
  List.ofFn (fun i : Fin n => extensionMask
    (fun j => if h : j < n then (lower ⟨j,h⟩).testBit i.val else false) n)

theorem triangularRows_strict {n : Nat} (lower : Fin n → Nat) (i j : Fin n) :
    strict (triangularRows n lower) i.val j.val = (lower j).testBit i.val := by
  simp [triangularRows, strict, testBit_extensionMask, i.isLt, j.isLt]

/-- A linear extension bounds the predecessor mask of label j by 2^j. -/
theorem triangular_coordinates (P : Type*) [PartialOrder P] [Fintype P]
    {n : Nat} (size : Fintype.card P = n) :
    ∃ lower : Fin n → Nat, (∀ i, lower i < 2 ^ i.val) ∧
      ∃ order : StrictOrder n (triangularRows n lower), Nonempty (CategoryOrder order ≃o P) := by
  classical
  letI : Fintype (LinearExtension P) := inferInstanceAs (Fintype P)
  let labels := Fintype.orderIsoFinOfCardEq (LinearExtension P) size
  let point : Fin n ≃ P := labels.toEquiv
  have increasing : StrictMono (toLinearExtension (α := P)) := by
    intro x y less
    exact lt_of_le_of_ne (toLinearExtension.monotone less.le) less.ne
  have earlier (i j : Fin n) (lt : point i < point j) : i < j :=
    labels.lt_iff_lt.mp (increasing lt)
  let bits (j : Fin n) (i : Nat) : Bool :=
    if h : i < n then decide (point ⟨i,h⟩ < point j) else false
  let lower (j : Fin n) := extensionMask (bits j) j.val
  have bit (i j : Fin n) : (lower j).testBit i.val = true ↔ point i < point j := by
    simp only [lower, testBit_extensionMask, bits, i.isLt, dite_true]
    by_cases low : i.val < j.val
    · simp [low]
    · simp [low, show ¬ point i < point j from fun compared => low (earlier i j compared)]
  have less (i j : Fin n) :
      strict (triangularRows n lower) i.val j.val = true ↔ point i < point j := by
    rw [triangularRows_strict]
    exact bit i j
  have checked : StrictOrder n (triangularRows n lower) := by
    constructor
    · intro i
      have fails : ¬ strict (triangularRows n lower) i.val i.val = true :=
        fun h => (lt_irrefl _) ((less i i).mp h)
      exact Bool.eq_false_iff.mpr fails
    · intro i j k ij jk
      exact (less i k).mpr ((less i j).mp ij |>.trans ((less j k).mp jk))
  have compare (a b : Fin n) :
      point a ≤ point b ↔ a = b ∨ strict (triangularRows n lower) a.val b.val = true := by
    rw [le_iff_eq_or_lt,point.apply_eq_iff_eq,less]
  exact ⟨lower, fun i => extensionMask_bound _ _,checked,⟨⟨point,fun {a b} => compare a b⟩⟩⟩

/-- Choose a triangular chart on the nonmaximal points and sort the maximal masks. -/
theorem core_coordinates (P : Type*) [PartialOrder P] [Fintype P] [DecidableEq P]
    {n k : Nat} (size : Fintype.card P = n + k) (topCount : (maxima P).card = k)
    (nontrivial : 1 < n + k) (connected : orderComponentCount P = 1) (clean : NoBeat P) :
    ∃ lower : Fin n → Nat, (∀ i, lower i < 2 ^ i.val) ∧
      StrictOrder n (triangularRows n lower) ∧
      ∃ upper : Fin k → Nat, BeatFreeMaximalAttachment n k (triangularRows n lower) upper ∧
      ∃ ord : StrictOrder (n+k) (maximalAttachmentRows n k (triangularRows n lower) upper),
        Nonempty (CategoryOrder ord ≃o P) := by
  classical
  letI : Fintype {p : P // ¬ IsMax p} := Fintype.ofFinite _
  letI : Fintype {p : P // IsMax p} := Fintype.ofFinite _
  let toTops : {p : P // IsMax p} ≃ (maxima P : Finset P) :=
    Equiv.subtypeEquivRight (fun _ => mem_maxima.symm)
  have ntop : Fintype.card {p : P // IsMax p} = k :=
    (Fintype.card_congr toTops).trans ((Fintype.card_coe _).trans topCount)
  have nbase : Fintype.card {p : P // ¬ IsMax p} = n := by
    have total := Fintype.card_congr (Equiv.sumCompl (IsMax : P → Prop))
    rw [Fintype.card_sum,size,ntop] at total
    omega
  obtain ⟨lower, bounded, baseOrder, ⟨baseIso⟩⟩ := triangular_coordinates {p : P // ¬ IsMax p} nbase
  obtain ⟨upper, valid, ord, iso⟩ :=
    covers_beatFreeMaximalAttachments P size topCount nontrivial connected clean baseOrder baseIso
  exact ⟨lower, bounded, baseOrder, upper, valid, ord, iso⟩

#print axioms triangularRows_strict
#print axioms triangular_coordinates
#print axioms core_coordinates

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

