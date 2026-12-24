module

public import FiniteTopologyR490ArchivedCoverGate
public import FiniteTopologyR490ArchivedNoBeatFast
public import FiniteTopologyLSWeakDeletionHighTargetCommonContractible
public import FiniteTopologyLSMaximalPairCover
import all FiniteTopologyR490ArchivedCoverGate
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold

open Topology ObstructionStructure WeakDeletionLevelLayouts WeakDeletionMaskedBeat
open R490FloorChecks
open private R490FloorChecks.CoverGate.col_lt_of_bounded from FiniteTopologyR490ArchivedCoverGate

set_option maxHeartbeats 0
set_option maxRecDepth 22000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

def columnCommonContracts (base : List Nat) (left right : Nat) : Bool :=
  let rows := rowsFromLowerFast base.length base
  orderCheck base.length rows &&
    maskedGreedy (upperMasks base.length rows) (lowerMasks base.length rows) base.length (left &&& right)

theorem cover_one_fewer_of_contractible_column_pair {n : Nat} {base top : List Nat}
    (len : (base ++ top).length = n)
    (bounded : ∀ col ∈ base ++ top, col < 2 ^ base.length)
    (ord : StrictOrder n (rowsFromLower n (base ++ top)))
    {i j : Fin top.length} (distinct : i ≠ j)
    (checks : columnCommonContracts base top[i.val] top[j.val] = true) :
    HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord))
      ((maxima (CategoryOrder ord)).card - 1) := by
  let cap (k : Fin top.length) : CategoryOrder ord := ⟨base.length+k.val, by
    have := k.isLt
    rw [List.length_append] at len
    omega⟩
  have capBound (k : Fin top.length) : base.length ≤ (cap k).val := by simp [cap]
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
    simp [cap]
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
  exact hasCategoricalOpenCover_one_fewer_than_maxima_of_pair (capMax i) (capMax j) capNe
    (contractible_pair_union_of_contractible_common_lower
      ((lowerSetHomeomorph iso).contractibleSpace_iff.mp smallLower))

theorem pairwise_with_noncontractible_column_overlap_of_six
    {n : Nat} {base top : List Nat}
    (len : (base ++ top).length = n)
    (bounded : ∀ col ∈ base ++ top, col < 2 ^ base.length)
    (ord : StrictOrder n (rowsFromLower n (base ++ top)))
    (peaks : (maxima (CategoryOrder ord)).card = 6)
    (before : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6) :
    top.Pairwise (fun a b => columnCommonContracts base a b = false) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  by_contra! passes
  let left : Fin top.length := ⟨i, hi⟩
  let right : Fin top.length := ⟨j, hj⟩
  have distinct : left ≠ right := fun same => lt.ne (congrArg Fin.val same)
  have cover := cover_one_fewer_of_contractible_column_pair len bounded ord distinct
    (show columnCommonContracts base top[left.val] top[right.val] = true from by simpa using passes)
  rw [peaks] at cover
  exact before.2 5 (by decide) cover

def contractibleColumnMask (base : List Nat) : Nat :=
  let r := rowsFromLowerFast base.length base
  if orderCheck base.length r then
    extensionMask (maskedGreedy (upperMasks base.length r) (lowerMasks base.length r) base.length)
      (2 ^ base.length)
  else 0

theorem contractibleColumnMask_testBit {base : List Nat} {left right : Nat}
    (fits : left &&& right < 2 ^ base.length) :
    (contractibleColumnMask base).testBit (left &&& right) = columnCommonContracts base left right := by
  unfold contractibleColumnMask columnCommonContracts
  by_cases h : orderCheck base.length (rowsFromLowerFast base.length base) = true
  · simp [h, testBit_extensionMask, fits]
  · simp [Bool.eq_false_iff.mpr h]

#print axioms cover_one_fewer_of_contractible_column_pair
#print axioms pairwise_with_noncontractible_column_overlap_of_six
#print axioms contractibleColumnMask_testBit

end FiniteTopology.R865DeepSixThreshold
