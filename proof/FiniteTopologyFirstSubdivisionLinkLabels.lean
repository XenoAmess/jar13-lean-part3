module

public import FiniteTopologyFirstSubdivisionLink
import all FiniteTopologyLSBinaryTwoWeakDeletion

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {C : Type v} [PartialOrder C]

/-- A binary cocycle supported on triples through r detects the
octahedron even when none of the triangles is maximal. -/
theorem separated_octahedron [Finite C] (contract : ContractibleSpace (WithLowerSet C))
    {a b r s u v : C} (rs : r ≠ s)
    (ar : a < r) (as' : a < s) (br : b < r) (bs : b < s)
    (ru : r < u) (rv : r < v) (su : s < u) (sv : s < v)
    (A B : C → Prop)
    (low : ∀ i j : C, i < j → j < r → (A i ↔ A j))
    (high : ∀ i j : C, r < i → i < j → (B i ↔ B j))
    (ha : A a) (hb : ¬ A b) (hu : B u) (hv : ¬ B v) : False := by
  classical
  let w (x y z : C) : ZMod 2 := if A x ∧ y = r ∧ B z then 1 else 0
  have closed : ∀ ⦃i j k l : C⦄, i < j → j < k → k < l →
      w j k l + w i k l + w i j l + w i j k = 0 := by
    intro i j k l ij jk kl
    have left : w j k l = w i k l := by
      by_cases e : k = r
      · subst k
        simp [w,low i j ij jk]
      · simp [w,e]
    have right : w i j l = w i j k := by
      by_cases e : j = r
      · subst j
        simp [w,high k l jk kl]
      · simp [w,e]
    rw [left,right,BinaryTwoCocycle.extension_binary_add_self,zero_add,
      BinaryTwoCocycle.extension_binary_add_self]
  let c := BinaryTwoCocycle.ofStrict w closed
  obtain ⟨f,h⟩ := BinaryTwoCocycle.exact_of_contractible c contract
  have H {x y z : C} (xy : x < y) (yz : y < z) :
      (if A x ∧ y = r ∧ B z then (1 : ZMod 2) else 0) =
      f x y + f x z + f y z := by
    simpa [c,BinaryTwoCocycle.ofStrict,w,xy.ne,yz.ne] using h xy.le yz.le
  have aaa := H ar ru
  have aab := H ar rv
  have aba := H as' su
  have abb := H as' sv
  have baa := H br ru
  have bab := H br rv
  have bba := H bs su
  have bbb := H bs sv
  simp [ha,hb,hu,hv,rs.symm] at aaa aab aba abb baa bab bba bbb
  apply one_ne_zero (α := ZMod 2)
  linear_combination aaa - aab - aba + abb - baa + bab + bba - bbb


variable {P : Type u} [PartialOrder P] {x : P}

/-- The two side labels may be defined on the entire deletion.
The weak link cannot separate both opposite pairs. -/
theorem weak_side_labels [Finite P] (weak : IsWeakPoint x)
    {a b r s u v : {y : P // y ≠ x}} (rs : r ≠ s)
    (ar : a < r) (as' : a < s) (br : b < r) (bs : b < s)
    (ru : r < u) (rv : r < v) (su : s < u) (sv : s < v)
    (ha : Linked a) (hb : Linked b) (hr : Linked r) (hs : Linked s)
    (hu : Linked u) (hv : Linked v)
    (A B : {y : P // y ≠ x} → Prop)
    (low : ∀ i j, i < j → j < r → (A i ↔ A j))
    (high : ∀ i j, r < i → i < j → (B i ↔ B j))
    (aa : A a) (ab : ¬ A b) (bu : B u) (bv : ¬ B v) : False := by
  let L := ComparableLink x
  let g : L → {y : P // y ≠ x} :=
    fun z => ⟨z.val, z.property.elim LT.lt.ne (fun e => e.ne.symm)⟩
  have contract : ContractibleSpace (WithLowerSet L) :=
    (contractible_upperSet_iff_lowerSet L).mp (comparableLink_contractible_of_weakPoint x weak)
  exact separated_octahedron contract
    (a := ⟨a.val,ha⟩) (b := ⟨b.val,hb⟩) (r := ⟨r.val,hr⟩) (s := ⟨s.val,hs⟩)
    (u := ⟨u.val,hu⟩) (v := ⟨v.val,hv⟩)
    (fun e => rs (congrArg g e)) ar as' br bs ru rv su sv
    (A ∘ g) (B ∘ g) (fun i j => low (g i) (g j)) (fun i j => high (g i) (g j))
    aa ab bu bv

#print axioms separated_octahedron
#print axioms weak_side_labels
end FiniteTopology.ChainIntervals.First
