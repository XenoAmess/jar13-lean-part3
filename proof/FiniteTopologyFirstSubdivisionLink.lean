module

public import FiniteTopologyFirstSubdivisionDiamond
import all FiniteTopologyLSBinaryTwoWeakDeletion

@[expose] public section

namespace FiniteTopology.ChainIntervals.First
open Set Topology SimpleGraph ObstructionStructure
universe u v
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {C : Type v} [PartialOrder C]


/-- A contractible finite poset of height at most two cannot contain
all eight triangles of a three-level octahedron. -/
theorem no_octahedron [Finite C] (contract : ContractibleSpace (WithLowerSet C))
    (short : ∀ ⦃i j k l : C⦄, i < j → j < k → k < l → False)
    {a b r s u v : C} (ab : a ≠ b) (rs : r ≠ s) (uv : u ≠ v)
    (ar : a < r) (as' : a < s) (br : b < r) (bs : b < s)
    (ru : r < u) (rv : r < v) (su : s < u) (sv : s < v) : False := by
  classical
  let w (x y z : C) : ZMod 2 := if x = a ∧ y = r ∧ z = u then 1 else 0
  let c := BinaryTwoCocycle.ofStrict w
    (fun _ _ _ _ ij jk kl => (short ij jk kl).elim)
  obtain ⟨f,h⟩ := BinaryTwoCocycle.exact_of_contractible c contract
  have H {x y z : C} (xy : x < y) (yz : y < z) :
      (if x = a ∧ y = r ∧ z = u then (1 : ZMod 2) else 0) =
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
  simp [ab.symm,rs.symm,uv.symm] at aaa aab aba abb baa bab bba bbb
  apply one_ne_zero (α := ZMod 2)
  linear_combination aaa - aab - aba + abb - baa + bab + bba - bbb

theorem height_two {r s : C} (mid : Middles r s) (rs : ¬ r ≤ s) (sr : ¬ s ≤ r)
    {i j k l : C} (ij : i < j) (jk : j < k) (kl : k < l) : False := by
  rcases mid ij jk with e | e <;> rcases mid jk kl with h | h <;> subst j <;> subst k
  · exact jk.ne rfl
  · exact rs jk.le
  · exact sr jk.le
  · exact jk.ne rfl

variable {P : Type u} [PartialOrder P] {x : P}

def Linked {x : P} (z : {y : P // y ≠ x}) : Prop := z.val < x ∨ x < z.val

/-- A weak mark cannot see two common minima, both middle points and
two common maxima at once. -/
theorem no_link_octahedron [Finite P] (weak : IsWeakPoint x)
    {a b r s u v : {y : P // y ≠ x}}
    (mid : Middles r s) (rs : ¬ r ≤ s) (sr : ¬ s ≤ r)
    (ab : a ≠ b) (uv : u ≠ v)
    (ar : a < r) (as' : a < s) (br : b < r) (bs : b < s)
    (ru : r < u) (rv : r < v) (su : s < u) (sv : s < v)
    (ha : Linked a) (hb : Linked b) (hr : Linked r) (hs : Linked s)
    (hu : Linked u) (hv : Linked v) : False := by
  let L := ComparableLink x
  let g : L → {y : P // y ≠ x} :=
    fun z => ⟨z.val, z.property.elim LT.lt.ne (fun e => e.ne.symm)⟩
  have short ⦃i j k l : L⦄ (ij : i < j) (jk : j < k) (kl : k < l) : False :=
    height_two mid rs sr (i := g i) (j := g j) (k := g k) (l := g l) ij jk kl
  have contract : ContractibleSpace (WithLowerSet L) :=
    (contractible_upperSet_iff_lowerSet L).mp (comparableLink_contractible_of_weakPoint x weak)
  exact no_octahedron contract short
    (a := ⟨a.val,ha⟩) (b := ⟨b.val,hb⟩) (r := ⟨r.val,hr⟩) (s := ⟨s.val,hs⟩)
    (u := ⟨u.val,hu⟩) (v := ⟨v.val,hv⟩)
    (fun e => ab (congrArg g e)) (fun e => rs (congrArg g e).le)
    (fun e => uv (congrArg g e)) ar as' br bs ru rv su sv

#print axioms no_octahedron
#print axioms height_two
#print axioms no_link_octahedron
end FiniteTopology.ChainIntervals.First
