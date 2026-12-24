module

public import FiniteTopologyUpperTreeColours
import FiniteTopologyNestedMaximaIntersection
import FiniteTopologyLSStable

@[expose] public section

namespace FiniteTopology.UpperTree
open Topology ObstructionStructure MaximalLowerHull
universe u
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {P : Type u} [PartialOrder P] [Finite P] {x : P} {c : Nat}
variable {colour : Peaks (Link x) → Fin c} {a b : Peaks (Link x)}

/-- Every monochromatic pair has two private predecessors unless at
least five nonmaximal points of the upper link are below both peaks. -/
theorem private_predecessor (valid : Compatible colour)
    (null : ContractibleSpace (WithUpperSet (Link x)))
    (ne : a ≠ b) (eq : colour a = colour b)
    (few : Nat.card (Common a.val b.val) ≤ 4) :
    ∃ q : Link x, q < b.val ∧ ¬ q ≤ a.val := by
  by_contra! nested
  obtain ⟨U,cat,full⟩ := (ordinary_category_one_of_contractible
    ((contractible_upperSet_iff_lowerSet _).mp null)).1
  have inside (y : Link x) : WithLowerSet.toLowerSet y ∈ U 0 := by
    obtain ⟨i,hi⟩ := full (WithLowerSet.toLowerSet y)
    exact Subsingleton.elim i (0 : Fin 1) ▸ hi
  have both := common_of_contractible_pair a.property b.property
    (fun e => ne (Subtype.ext e))
    (nested_pair b.property nested (cat 0) (inside a.val) (inside b.val))
  have five := five_of_contractible (a := a.val) (b := b.val)
    (valid a b ne eq) ((contractible_upperSet_iff_lowerSet _).mpr both)
  omega

theorem separated (valid : Compatible colour)
    (null : ContractibleSpace (WithUpperSet (Link x)))
    (small : Nat.card (Lower (Link x)) ≤ 3)
    (ne : a ≠ b) (eq : colour a = colour b) {z : Link x}
    (za : z ≤ a.val) (zb : z ≤ b.val) : False := by
  classical
  have diff : a.val ≠ b.val := fun e => ne (Subtype.ext e)
  have low {u : Link x} (ua : u ≤ a.val) (ub : u ≤ b.val) : ¬ IsMax u := by
    intro top
    exact diff ((top.eq_of_le ua).symm.trans (top.eq_of_le ub))
  let toLow (u : Common a.val b.val) : Lower (Link x) :=
    ⟨u.val,low u.property.1 u.property.2⟩
  have inj : Function.Injective toLow :=
    fun _ _ e => Subtype.ext (congrArg (fun t : Lower (Link x) => t.val) e)
  have few := (Nat.card_le_card_of_injective _ inj).trans small
  obtain ⟨q,qb,qa⟩ := private_predecessor valid null ne eq (by omega)
  have za' := lt_of_le_of_ne za (fun e => low za zb (e.symm ▸ a.property))
  have zb' := lt_of_le_of_ne zb (fun e => low za zb (e.symm ▸ b.property))
  obtain ⟨w,p,wa,wb,wz,_,pa,pz,pw,_⟩ := third valid null ne eq za' zb'
  let Z : Lower (Link x) := ⟨z,low za zb⟩
  let W : Lower (Link x) := ⟨w,low wa.le wb.le⟩
  let T : Lower (Link x) := ⟨p,fun h => h.not_lt pa⟩
  let Q : Lower (Link x) := ⟨q,fun h => h.not_lt qb⟩
  have WZ : W ≠ Z := fun e => wz (congrArg (fun t : Lower (Link x) => t.val) e).le
  have TZ : T ≠ Z := fun e => pz (congrArg (fun t : Lower (Link x) => t.val) e)
  have TW : T ≠ W := fun e => pw (congrArg (fun t : Lower (Link x) => t.val) e)
  have outside (y : Lower (Link x)) (ya : y.val ≤ a.val) : Q ≠ y :=
    fun e => qa ((congrArg (fun t : Lower (Link x) => t.val) e).le.trans ya)
  let _ : Fintype P := Fintype.ofFinite P
  let B : Finset (Lower (Link x)) := {Q,T,W,Z}
  have four : B.card = 4 := by
    simp [B,outside T pa.le,outside W wa.le,outside Z za,TW,TZ,WZ]
  have size := B.card_le_univ
  rw [Nat.card_eq_fintype_card] at small
  omega

#print axioms private_predecessor
#print axioms separated
end FiniteTopology.UpperTree
