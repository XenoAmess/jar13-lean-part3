module

public import FiniteTopologyR865DeepSixOriginalTightColumnOverlap
public import FiniteTopologyLSDiscreteMaxima
import all FiniteTopologyLSDiscreteMaxima
import all FiniteTopologyLSMaximalPairCover
import all FiniteTopologyR490ArchivedCoverGate
import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Preorder.Finite

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold

open Set Topology ObstructionStructure WeakDeletionLevelLayouts WeakDeletionMaskedBeat
open R490FloorChecks R490FloorChecks.CoverGate
open private DiscreteMaxima.principal_lower_categorical from FiniteTopologyLSDiscreteMaxima
open private R490FloorChecks.CoverGate.col_lt_of_bounded from FiniteTopologyR490ArchivedCoverGate

set_option maxHeartbeats 0
set_option maxRecDepth 22000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

universe u

/-- Two disjoint categorical pairs sharpen the usual bound by two. -/
theorem cover_two_fewer_of_disjoint_categorical_pairs
    {P : Type u} [PartialOrder P] [Fintype P] {a b c d : P}
    (ma : IsMax a) (mb : IsMax b) (mc : IsMax c) (md : IsMax d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (left : IsCategoricalOpen {x : WithLowerSet P | x.ofLowerSet ≤ a ∨ x.ofLowerSet ≤ b})
    (right : IsCategoricalOpen {x : WithLowerSet P | x.ofLowerSet ≤ c ∨ x.ofLowerSet ≤ d}) :
    HasCategoricalOpenCover (WithLowerSet P) ((maxima P).card - 2) := by
  classical
  let U : Set (WithLowerSet P) := {x | x.ofLowerSet ≤ a ∨ x.ofLowerSet ≤ b}
  let V : Set (WithLowerSet P) := {x | x.ofLowerSet ≤ c ∨ x.ofLowerSet ≤ d}
  let kept := ((maxima P).erase b).erase d
  have count : kept.card = (maxima P).card - 2 := by
    dsimp only [kept]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm bd,mem_maxima.mpr md⟩),
      Finset.card_erase_of_mem (mem_maxima.mpr mb)]
    omega
  let e : kept ≃ Fin ((maxima P).card - 2) :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe kept).trans count)
  let charts (i : Fin ((maxima P).card - 2)) : Set (WithLowerSet P) :=
    if (e.symm i).val = a then U else
      if (e.symm i).val = c then V else Iic (WithLowerSet.toLowerSet (e.symm i).val)
  refine ⟨charts, ?_, ?_⟩
  · intro i
    by_cases h : (e.symm i).val = a
    · simpa only [charts, if_pos h] using left
    · by_cases g : (e.symm i).val = c
      · simpa only [charts, if_neg h, if_pos g] using right
      · simpa only [charts, if_neg h, if_neg g] using
          DiscreteMaxima.principal_lower_categorical (WithLowerSet.toLowerSet (e.symm i).val)
  · intro x
    obtain ⟨q, hx, maxim⟩ := (Set.toFinite (Ici x.ofLowerSet)).exists_maximalFor
      id _ ⟨x.ofLowerSet, le_rfl⟩
    have mq : IsMax q := fun y hy => maxim (hx.trans hy) hy
    have aKept : a ∈ kept := Finset.mem_erase.mpr ⟨ad,Finset.mem_erase.mpr ⟨ab,mem_maxima.mpr ma⟩⟩
    have cKept : c ∈ kept := Finset.mem_erase.mpr ⟨cd,Finset.mem_erase.mpr ⟨Ne.symm bc,mem_maxima.mpr mc⟩⟩
    by_cases qb : q = b
    · let i := e ⟨a,aKept⟩
      have center : (e.symm i).val = a := by simp [i]
      exact ⟨i, by simpa only [charts, center, if_true] using (show x ∈ U from Or.inr (qb ▸ hx))⟩
    · by_cases qd : q = d
      · let i := e ⟨c,cKept⟩
        have center : (e.symm i).val = c := by simp [i]
        exact ⟨i, by simpa only [charts, center, if_neg (Ne.symm ac), if_true] using
          (show x ∈ V from Or.inr (qd ▸ hx))⟩
      · let i := e ⟨q,Finset.mem_erase.mpr ⟨qd,Finset.mem_erase.mpr ⟨qb,mem_maxima.mpr mq⟩⟩⟩
        have center : (e.symm i).val = q := by simp [i]
        refine ⟨i, ?_⟩
        by_cases qa : q = a
        · simpa only [charts, center, if_pos qa] using (show x ∈ U from Or.inl (qa ▸ hx))
        · by_cases qc : q = c
          · simpa only [charts, center, if_neg qa, if_pos qc] using (show x ∈ V from Or.inl (qc ▸ hx))
          · simpa only [charts, center, if_neg qa, if_neg qc] using
              (show x ∈ Iic (WithLowerSet.toLowerSet q) from hx)

/-- Internal contractibility is one way to certify each of the two pairs. -/
theorem cover_two_fewer_of_disjoint_contractible_pairs
    {P : Type u} [PartialOrder P] [Fintype P] {a b c d : P}
    (ma : IsMax a) (mb : IsMax b) (mc : IsMax c) (md : IsMax d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (left : ContractibleSpace (WithLowerSet {x : P // x ≤ a ∨ x ≤ b}))
    (right : ContractibleSpace (WithLowerSet {x : P // x ≤ c ∨ x ≤ d})) :
    HasCategoricalOpenCover (WithLowerSet P) ((maxima P).card - 2) := by
  let U : Set P := {x | x ≤ a ∨ x ≤ b}
  let V : Set P := {x | x ≤ c ∨ x ≤ d}
  have lowerU : IsLowerSet U := fun _ _ h mem => mem.imp h.trans h.trans
  have lowerV : IsLowerSet V := fun _ _ h mem => mem.imp h.trans h.trans
  exact cover_two_fewer_of_disjoint_categorical_pairs
    ma mb mc md ab ac ad bc bd cd (categorical_lower_subtype_of_contractible U lowerU left)
    (categorical_lower_subtype_of_contractible V lowerV right)

#print axioms cover_two_fewer_of_disjoint_categorical_pairs
#print axioms cover_two_fewer_of_disjoint_contractible_pairs



def topColumnPoint {n : Nat} {base top : List Nat}
    (ord : StrictOrder n (rowsFromLower n (base ++ top)))
    (len : (base ++ top).length = n) (k : Fin top.length) : CategoryOrder ord :=
  ⟨base.length+k.val, by
    have := k.isLt
    rw [List.length_append] at len
    omega⟩

theorem topColumnPoint_injective {n : Nat} {base top : List Nat}
    (ord : StrictOrder n (rowsFromLower n (base ++ top))) (len : (base ++ top).length = n) :
    Function.Injective (topColumnPoint ord len) := by
  intro i j eq
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

theorem checked_column_pair_is_contractible {n : Nat} {base top : List Nat}
    (len : (base ++ top).length = n)
    (bounded : ∀ col ∈ base ++ top, col < 2 ^ base.length)
    (ord : StrictOrder n (rowsFromLower n (base ++ top)))
    {i j : Fin top.length} (distinct : i ≠ j)
    (checks : columnCommonContracts base top[i.val] top[j.val] = true) :
    let cap := topColumnPoint ord len
    IsMax (cap i) ∧ IsMax (cap j) ∧
      ContractibleSpace (WithLowerSet {x : CategoryOrder ord // x ≤ cap i ∨ x ≤ cap j}) := by
  let cap := topColumnPoint ord len
  have capBound (k : Fin top.length) : base.length ≤ (cap k).val := by simp [cap, topColumnPoint]
  have capMax (k : Fin top.length) : IsMax (cap k) := by
    intro y cy
    by_contra notLe
    have edge : strict (rowsFromLower n (base ++ top)) (cap k).val y.val = true :=
      lt_of_le_of_ne cy (fun e => notLe (le_of_eq e.symm))
    have columnEdge := (strict_rowsFromLower n (base ++ top)
      (show Fin n from cap k) (show Fin n from y)).symm.trans edge
    have small := (R490FloorChecks.CoverGate.col_lt_of_bounded bounded y.val).trans_le
      (Nat.pow_le_pow_right (by decide) (capBound k))
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow small).symm.trans columnEdge)
  have capNe : cap i ≠ cap j := by
    intro same
    exact distinct (Fin.ext (Nat.add_left_cancel (congrArg Fin.val same)))
  have capColumn (q : Fin top.length) : (base ++ top)[(cap q).val]?.getD 0 = top[q.val] := by
    rw [List.getElem?_append_right (capBound q)]
    simp [cap, topColumnPoint]
  have inCap (x : CategoryOrder ord) (q : Fin top.length) :
      x < cap q ↔ top[q.val].testBit x.val = true := by
    change strict (rowsFromLower n (base ++ top)) x.val (cap q).val = true ↔ _
    have relation := strict_rowsFromLower n (base ++ top)
      (show Fin n from x) (show Fin n from cap q)
    exact Iff.of_eq (congrArg (· = true)
      (relation.trans (congrArg (fun col : Nat => col.testBit x.val) (capColumn q))))
  let W := {x : CategoryOrder ord // x ≤ cap i ∧ x ≤ cap j}
  let kept := top[i.val] &&& top[j.val]
  let active := activePoints base.length kept
  let r := rowsFromLower base.length base
  have valid : orderCheck base.length r = true ∧
      greedyBeatContraction r base.length active = true := by
    simpa only [columnCommonContracts, rowsFromLowerFast_eq, Bool.and_eq_true, maskedGreedy_eq]
      using checks
  let head := orderCheck_sound valid.1
  have within (k : Nat) (mem : k ∈ active) : k < base.length := (mem_activePoints.mp mem).1
  have few : active.length ≤ base.length + 1 := by
    have bound : active.length ≤ (List.range base.length).length := List.length_filter_le ..
    simp only [List.length_range] at bound
    omega
  have smallUpper : ActiveContractible head active :=
    (greedyBeatContraction_iff head (List.nodup_range.filter kept.testBit) within few).mp valid.2
  let V := {x : CategoryOrder head // x.val ∈ active}
  have smallLower : ContractibleSpace (WithLowerSet V) :=
    (contractible_upperSet_iff_lowerSet V).mp smallUpper
  have fits : base.length ≤ n := by rw [List.length_append] at len; omega
  let incl (y : V) : CategoryOrder ord := ⟨y.val.val, y.val.isLt.trans_le fits⟩
  have next (x : W) : x.val < cap i ∧ x.val < cap j := by
    refine ⟨lt_of_le_of_ne x.property.1 ?_, lt_of_le_of_ne x.property.2 ?_⟩
    · intro same
      have h : cap i ≤ cap j := same ▸ x.property.2
      exact capNe (le_antisymm h (capMax i h))
    · intro same
      have h : cap j ≤ cap i := same ▸ x.property.1
      exact capNe (le_antisymm (capMax j h) h)
  have small (x : W) : x.val.val < base.length := by
    by_contra notLow
    have tooHigh : base.length ≤ x.val.val := Nat.le_of_not_gt notLow
    have cMax := bounded top[i.val] (List.mem_append_right _ (List.getElem_mem i.isLt))
    have limit := cMax.trans_le (Nat.pow_le_pow_right (by decide) tooHigh)
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow limit).symm.trans
      ((inCap x.val i).mp (next x).1))
  let iso : V ≃o W := {
    toFun := fun y =>
      have bits : top[i.val].testBit y.val.val = true ∧ top[j.val].testBit y.val.val = true := by
        simpa only [kept, Nat.testBit_and, Bool.and_eq_true] using (mem_activePoints.mp y.property).2
      ⟨incl y, ⟨((inCap (incl y) i).mpr bits.1).le, ((inCap (incl y) j).mpr bits.2).le⟩⟩
    invFun := fun x => ⟨⟨x.val.val, small x⟩, mem_activePoints.mpr
      ⟨small x, by simp only [kept, Nat.testBit_and, Bool.and_eq_true];
                   exact ⟨(inCap x.val i).mp (next x).1, (inCap x.val j).mp (next x).2⟩⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := by
      intro x y
      change (incl x = incl y ∨ strict (rowsFromLower n (base ++ top)) (incl x).val (incl y).val = true) ↔
        (x.val = y.val ∨ strict r x.val.val y.val.val = true)
      have same : (incl x = incl y) ↔ x.val = y.val :=
        ⟨fun h => Fin.ext (congrArg (fun z : CategoryOrder ord => z.val) h),
          fun h => Fin.ext (congrArg (fun z : CategoryOrder head => z.val) h)⟩
      have rel : strict (rowsFromLower n (base ++ top)) (incl x).val (incl y).val =
          strict r x.val.val y.val.val := by
        have bound : (incl y).val < base.length := y.val.isLt
        rw [strict_rowsFromLower, List.getElem?_append_left bound]
        exact (strict_rowsFromLower base.length base x.val y.val).symm
      rw [same, rel]
  }
  exact ⟨capMax i, capMax j, contractible_pair_union_of_contractible_common_lower
    ((lowerSetHomeomorph iso).contractibleSpace_iff.mp smallLower)⟩


/-- Only the short list of pairs with contractible common lower set is searched. -/
def checkedColumnPairs (cache : Nat) (top : List Nat) :
    List (Fin top.length × Fin top.length) :=
  (List.finRange top.length).flatMap fun i =>
    ((List.finRange top.length).filter fun j =>
      decide (i < j) && cache.testBit (top[i.val] &&& top[j.val])).map (i, ·)

def hasDisjointCheckedColumnPairs (cache : Nat) (top : List Nat) : Bool :=
  let pairs := checkedColumnPairs cache top
  pairs.any fun a => pairs.any fun b => decide
    (a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2)

private theorem checkedColumnPairs_sound {base top : List Nat} {p : Fin top.length × Fin top.length}
    (bounded : ∀ c ∈ top, c < 2 ^ base.length)
    (member : p ∈ checkedColumnPairs (contractibleColumnMask base) top) :
    p.1 ≠ p.2 ∧ columnCommonContracts base top[p.1.val] top[p.2.val] = true := by
  obtain ⟨i, _, hit⟩ := List.mem_flatMap.mp member
  obtain ⟨j, listed, rfl⟩ := List.mem_map.mp hit
  obtain ⟨_, accepted⟩ := List.mem_filter.mp listed
  obtain ⟨increased, yes⟩ := Bool.and_eq_true_iff.mp accepted
  have fits : top[i.val] &&& top[j.val] < 2 ^ base.length :=
    Nat.and_le_right.trans_lt (bounded _ (List.getElem_mem j.isLt))
  exact ⟨(of_decide_eq_true increased : i < j).ne, (contractibleColumnMask_testBit fits).symm.trans yes⟩

theorem cover_two_fewer_of_disjoint_checked_columns {n : Nat} {base top : List Nat}
    (len : (base ++ top).length = n)
    (bounded : ∀ c ∈ base ++ top, c < 2 ^ base.length)
    (ord : StrictOrder n (rowsFromLower n (base ++ top)))
    (checked : hasDisjointCheckedColumnPairs (contractibleColumnMask base) top = true) :
    HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord))
      ((maxima (CategoryOrder ord)).card - 2) := by
  obtain ⟨left, leftListed, found⟩ := List.any_eq_true.mp checked
  obtain ⟨right, rightListed, different⟩ := List.any_eq_true.mp found
  obtain ⟨ac, ad, bc, bd⟩ := of_decide_eq_true different
  have topBound (c : Nat) (mem : c ∈ top) : c < 2 ^ base.length :=
    bounded c (List.mem_append_right _ mem)
  obtain ⟨ab, first⟩ := checkedColumnPairs_sound topBound leftListed
  obtain ⟨cd, second⟩ := checkedColumnPairs_sound topBound rightListed
  obtain ⟨ma, mb, firstUnion⟩ := checked_column_pair_is_contractible len bounded ord ab first
  obtain ⟨mc, md, secondUnion⟩ := checked_column_pair_is_contractible len bounded ord cd second
  have separate := topColumnPoint_injective ord len
  exact cover_two_fewer_of_disjoint_contractible_pairs ma mb mc md
    (fun h => ab (separate h)) (fun h => ac (separate h)) (fun h => ad (separate h))
    (fun h => bc (separate h)) (fun h => bd (separate h)) (fun h => cd (separate h))
    firstUnion secondUnion

#print axioms checked_column_pair_is_contractible
#print axioms cover_two_fewer_of_disjoint_checked_columns

end FiniteTopology.R865DeepSixThreshold
