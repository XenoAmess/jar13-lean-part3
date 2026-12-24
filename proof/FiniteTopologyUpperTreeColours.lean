module

public import FiniteTopologyUpperTreeIncidence
public import FiniteTopologyMaximalPairSpareVertices
public import FiniteTopologyRelativeDeletionBound
import FiniteTopologyLSCategoricalPeakCut
import FiniteTopologyLSStable

@[expose] public section

namespace FiniteTopology.UpperTree
open Topology ObstructionStructure ChartLifting MaximalLowerHull
universe u
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {R : Type u} [PartialOrder R] [Finite R]

/-- In a contractible order a common predecessor of two peaks cannot
be isolated below just one of them if there is another common predecessor. -/
theorem reconnect {a b z w : R} (upper : ContractibleSpace (WithUpperSet R))
    (ha : IsMax a) (ne : a ≠ b)
    (za : z < a) (zb : z ≤ b) (wa : w < a) (wb : w ≤ b) (wz : w ≠ z) :
    ∃ p : R, p < a ∧ p ≠ z ∧ (p ≤ z ∨ z ≤ p) := by
  obtain ⟨U,cat,full⟩ := (ordinary_category_one_of_contractible
    ((contractible_upperSet_iff_lowerSet R).mp upper)).1
  have inside (y : R) : WithLowerSet.toLowerSet y ∈ U 0 := by
    obtain ⟨i,hi⟩ := full (WithLowerSet.toLowerSet y)
    exact Subsingleton.elim i (0 : Fin 1) ▸ hi
  by_contra none
  apply not_categorical_of_shared_peak_cut ha ne za wa zb wb (fun p => p = z)
    rfl wz _ (inside a) (inside b) (cat 0)
  intro p q pa qa pq
  constructor
  · rintro rfl
    exact Classical.byContradiction (fun diff => none ⟨q,qa,diff,Or.inr pq⟩)
  · rintro rfl
    exact Classical.byContradiction (fun diff => none ⟨p,pa,diff,Or.inl pq⟩)

abbrev Link {P : Type u} [PartialOrder P] (x : P) := {y : P // x < y}
variable {P : Type u} [PartialOrder P] {x : P}

def Compatible {c : Nat} (colour : Peaks (Link x) → Fin c) : Prop :=
  ∀ a b, a ≠ b → colour a = colour b → x ∈ hull ({a.val.val,b.val.val} : Set P)

theorem colour_exists [Fintype P] {c : Nat}
    (tight : ¬ HasCategoricalOpenCover (WithLowerSet P) ((maxima P).card - 1))
    (cover : RelativeCover ({x} : Set P) c) :
    ∃ colour : Peaks (Link x) → Fin c, Compatible colour := by
  classical
  obtain ⟨U,cat,all⟩ := cover
  let q (a : Peaks (Link x)) : {p : P // p ≠ x} := ⟨a.val.val,a.val.property.ne'⟩
  have hit (a : Peaks (Link x)) : ∃ i, WithLowerSet.toLowerSet (q a) ∈ U i := by
    obtain ⟨i,_,hi⟩ := all (q a)
      (mem_affected.mpr ⟨ambient_max a.property,x,rfl,a.val.property.le⟩)
    exact ⟨i,hi⟩
  choose f hf using hit
  refine ⟨f,?_⟩
  intro a b ne same
  apply forced_pair (ambient_max a.property) (ambient_max b.property)
    (fun eq => ne (Subtype.ext (Subtype.ext eq))) (q a).property (q b).property
    tight (cat (f a)) (hf a)
  exact same.symm ▸ hf b

/-- Each peak of a monochromatic pair that meets has at least three
strict predecessors. Every common vertex must see another vertex below
the chosen peak by a comparison in the link. -/
theorem third [Finite P] {c : Nat} {colour : Peaks (Link x) → Fin c}
    (valid : Compatible colour) (null : ContractibleSpace (WithUpperSet (Link x)))
    {a b : Peaks (Link x)} (ne : a ≠ b) (eq : colour a = colour b)
    {z : Link x} (za : z < a.val) (zb : z < b.val) :
    ∃ w p : Link x, w < a.val ∧ w < b.val ∧ ¬ w ≤ z ∧ ¬ z ≤ w ∧
      p < a.val ∧ p ≠ z ∧ p ≠ w ∧ (p ≤ z ∨ z ≤ p) := by
  obtain ⟨u,xu,ua,ub,uz,zu⟩ :=
    no_comparable_center (valid a b ne eq) z.val z.property za.le zb.le
  let w : Link x := ⟨u,xu⟩
  have diff : a.val ≠ b.val := fun e => ne (Subtype.ext e)
  have wa := lt_of_le_of_ne (show w ≤ a.val from ua)
    (fun e => diff (a.property.eq_of_le (e ▸ (show w ≤ b.val from ub))))
  have wb := lt_of_le_of_ne (show w ≤ b.val from ub)
    (fun e => diff (b.property.eq_of_le (e ▸ (show w ≤ a.val from ua))).symm)
  obtain ⟨p,pa,pz,touch⟩ := reconnect null a.property diff za zb.le wa wb.le (fun e => uz e.le)
  exact ⟨w,p,wa,wb,uz,zu,pa,pz,fun e =>
    (show w ≤ z ∨ z ≤ w from e ▸ touch).elim uz zu,touch⟩

/-- All peaks above a fixed lower vertex require distinct colours if
the upper link has height at most one. -/
theorem degree_bound [Finite P] {c : Nat} {colour : Peaks (Link x) → Fin c}
    (valid : Compatible colour) (null : ContractibleSpace (WithUpperSet (Link x)))
    (height : HeightLEOne (Link x)) (z : Lower (Link x)) :
    Nat.card {y : Link x // z.val < y} ≤ c := by
  let A := {y : Link x // z.val < y}
  let top (a : A) : Peaks (Link x) :=
    ⟨a.val,fun _ h => (lt_or_eq_of_le h).elim
      (fun k => (height a.property k).elim) Eq.ge⟩
  have inj : Function.Injective (fun a => colour (top a)) := by
    intro a b eq
    by_contra diff
    have ne : top a ≠ top b := fun e => diff (Subtype.ext (congrArg (fun p : Peaks (Link x) => p.val) e))
    obtain ⟨_,p,_,_,_,_,pa,pz,_,touch⟩ := third valid null ne eq a.property b.property
    rcases touch with low | high
    · exact height (lt_of_le_of_ne low pz) a.property
    · exact height (lt_of_le_of_ne high (Ne.symm pz)) pa
  exact (Nat.card_le_card_of_injective _ inj).trans_eq (Nat.card_fin c)

#print axioms reconnect
#print axioms colour_exists
#print axioms third
#print axioms degree_bound
end FiniteTopology.UpperTree
