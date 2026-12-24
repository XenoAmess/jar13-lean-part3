module

public import FiniteTopologyR865DeepSixOriginalTightColumnOverlap
public import FiniteTopologyR865DeepSixSparseMiddleWeakMinima

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold

open Topology WeakDeletionLevelLayouts WeakDeletionMaskedBeat R490FloorChecks

set_option maxRecDepth 25000
set_option maxHeartbeats 2500000

theorem lower_link_rejected_by_prefix_mask {n : Nat} {base top : List Nat}
    (ord : StrictOrder n (rowsFromLower n (base++top))) (headFits : base.length≤n)
    (headChecked : orderCheck base.length (rowsFromLowerFast base.length base)=true)
    (x : CategoryOrder ord) (cutInside : x.val<base.length)
    (columnFits : (base[x.val]?.getD 0)<2^base.length)
    (denied : (contractibleColumnMask base).testBit (base[x.val]?.getD 0)=false) :
    ¬ ContractibleSpace (WithUpperSet {q : CategoryOrder ord // q<x}) := by
  intro contractible
  let column := base[x.val]?.getD 0
  let r := rowsFromLower base.length base
  have orderHead : orderCheck base.length r=true := by simpa only [r,rowsFromLowerFast_eq] using headChecked
  let head := orderCheck_sound orderHead
  let active := activePoints base.length column
  let V := {q : CategoryOrder head // q.val∈active}
  let W := {q : CategoryOrder ord // q<x}
  let incl (q : V) : CategoryOrder ord := ⟨q.val.val,q.val.isLt.trans_le headFits⟩
  have cutIn (q : CategoryOrder ord) : q<x ↔ column.testBit q.val=true := by
    change strict (rowsFromLower n (base++top)) q.val x.val=true ↔ _
    rw [strict_rowsFromLower n (base++top) (show Fin n from q) (show Fin n from x),
      List.getElem?_append_left cutInside]
  have small (q : W) : q.val.val<base.length := by
    by_contra! outside
    have fit : column<2^base.length := columnFits
    have stopped := Nat.testBit_lt_two_pow (fit.trans_le (Nat.pow_le_pow_right (by decide) outside))
    exact Bool.false_ne_true (stopped.symm.trans ((cutIn _).mp q.property))
  let iso : V ≃o W := {
    toFun := fun q => ⟨incl q,(cutIn _).mpr (mem_activePoints.mp q.property).2⟩
    invFun := fun q => ⟨⟨q.val.val,small q⟩,mem_activePoints.mpr ⟨small q,(cutIn _).mp q.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := by
      intro x y
      change (incl x = incl y ∨ strict (rowsFromLower n (base++top)) (incl x).val (incl y).val = true) ↔
        (x.val = y.val ∨ strict r x.val.val y.val.val = true)
      have same : incl x = incl y ↔ x.val = y.val :=
        ⟨fun h => Fin.ext (congrArg (fun z : CategoryOrder ord => z.val) h),
         fun h => Fin.ext (congrArg (fun z : CategoryOrder head => z.val) h)⟩
      have rel : strict (rowsFromLower n (base++top)) (incl x).val (incl y).val =
          strict r x.val.val y.val.val := by
        have bound : (incl y).val<base.length := y.val.isLt
        rw [strict_rowsFromLower,List.getElem?_append_left bound]
        exact (strict_rowsFromLower base.length base x.val y.val).symm
      rw [same,rel] }
  have smallContract : ActiveContractible head active :=
    (upperSetHomeomorph iso).contractibleSpace_iff.mpr contractible
  have inside (k : Nat) (present : k∈active) : k<base.length := (mem_activePoints.mp present).1
  have few : active.length≤base.length+1 := by
    have bound : active.length ≤ (List.range base.length).length := List.length_filter_le ..
    simp only [List.length_range] at bound
    omega
  have reduced : greedyBeatContraction r base.length active=true :=
    (greedyBeatContraction_iff head (List.nodup_range.filter column.testBit) inside few).mpr smallContract
  have pass : columnCommonContracts base column column=true := by
    simp only [columnCommonContracts,rowsFromLowerFast_eq,Nat.and_self,maskedGreedy_eq,Bool.and_eq_true]
    exact ⟨orderHead,reduced⟩
  have fit : column &&& column < 2^base.length := by simpa only [Nat.and_self] using columnFits
  have bit := contractibleColumnMask_testBit (base:=base) (left:=column) (right:=column) fit
  rw [Nat.and_self] at bit
  exact Bool.false_ne_true (denied.symm.trans (bit.trans pass))

#print axioms lower_link_rejected_by_prefix_mask

end FiniteTopology.R865DeepSixThreshold