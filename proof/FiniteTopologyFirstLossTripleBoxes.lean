module

public import FiniteTopologyFirstLossTriples
public import FiniteTopologyLSOneCoordinateTrap

@[expose] public section

namespace FiniteTopology.FirstLossTriples
open Topology
set_option autoImplicit false
set_option maxHeartbeats 3600000
universe u
variable {Y : Type u} [PartialOrder Y] {a b c : Y}

def Sealed (T : Y → Prop) (M : Y → Y → Prop) (i v : Y) : Prop :=
  ∀ q, T q → q ≠ i →
    (q ≤ i → ∃ w, M q w ∧ w ≤ v) ∧ (i ≤ q → ∃ w, M q w ∧ v ≤ w)

/-- The same coordinate sets work for all intermediate subspaces.
Only the original order and the three specified points enter the tests. -/
theorem of_boxes [Finite Y] (T : Y → Prop) (M : Y → Y → Prop)
    (support : ∀ i, T i → Forced a b c i)
    (start : ∀ i, T i → M i i)
    (away : ∀ v, Possible a b c v → ∃ i, T i ∧ ¬ M i v)
    (stable : ∀ i, T i → ∀ v, Possible a b c v →
      (∃ w, M i w ∧ (w ≤ v ∨ v ≤ w)) → Sealed T M i v → M i v) :
    Obstructs a b c := by
  intro S low high null
  let R := {z : Y // S z}
  let bank (f : R →o R) := ∀ z : R, T z.val → M z.val (f z).val
  have step {f g : R →o R} (i : R) (cmp : f i ≤ g i ∨ g i ≤ f i)
      (fixed : ∀ z, z ≠ i → f z = g z) (initial : bank f) : bank g := by
    intro z hz
    by_cases eq : z = i
    · subst z
      refine stable i.val hz (g i).val (high _ (g i).property) ⟨(f i).val,initial i hz,cmp⟩ ?_
      intro q tq qi
      let x : R := ⟨q,low q (support q tq)⟩
      have xi : x ≠ i := fun h => qi (congrArg Subtype.val h)
      constructor
      · intro le
        refine ⟨(f x).val,initial x tq,?_⟩
        rw [fixed x xi]
        exact g.monotone (show x ≤ i from le)
      · intro le
        refine ⟨(f x).val,initial x tq,?_⟩
        rw [fixed x xi]
        exact g.monotone (show i ≤ x from le)
    · rw [← fixed z eq]
      exact initial z hz
  have path {f g : R →o R} (rel : OneCoordinateLE f g) : bank f ↔ bank g := by
    obtain ⟨i,le,fixed⟩ := rel
    exact ⟨step i (Or.inl le) fixed,step i (Or.inr le) (fun z h => (fixed z h).symm)⟩
  have contract : ContractibleSpace (WithLowerSet R) :=
    (contractible_upperSet_iff_lowerSet _).mp null
  obtain ⟨z,hom⟩ := (contractible_iff_id_nullhomotopic _).mp contract
  let finalMap := OrderHom.const R z.ofLowerSet
  have move : (WithLowerSet.map (OrderHom.id : R →o R)).Homotopic (WithLowerSet.map finalMap) := hom
  have last := (oneCoordinateTrap_of_lowerSet_homotopic path move).mp
    (fun z hz => start z.val hz)
  obtain ⟨i,ti,ne⟩ := away z.ofLowerSet.val (high _ z.ofLowerSet.property)
  exact ne (last ⟨i,low i (support i ti)⟩ ti)

#print axioms of_boxes
end FiniteTopology.FirstLossTriples