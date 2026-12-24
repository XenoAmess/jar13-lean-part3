module

public import FiniteTopologyDeepEightMarkedEndpointCatalogue

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder

/-- A permutation witness from a normalized labelled source to a candidate row. -/
structure MarkedPermutationWitness where
  source : Rows
  targetIndex : Nat
  labels : Vector (Fin 13) 13

def MarkedPermutationWitness.same (w : MarkedPermutationWitness) (target : Rows) : Prop :=
  Function.Injective w.labels.get ∧ w.labels.get 12 = 12 ∧
    ∀ a b : Fin 13, strict w.source a.val b.val =
      strict target (w.labels.get a).val (w.labels.get b).val

instance (w : MarkedPermutationWitness) (target : Rows) :
    Decidable (w.same target) := by
  unfold MarkedPermutationWitness.same Function.Injective
  infer_instance

def MarkedPermutationWitness.check (w : MarkedPermutationWitness) : Bool :=
  match checkedCases[w.targetIndex]? with
  | some target => decide (w.same target.rows)
  | none => false

theorem MarkedPermutationWitness.check_sound (w : MarkedPermutationWitness)
    (h : w.check = true) (origin : StrictOrder 13 w.source) :
    ∃ target ∈ checkedCases, ∃ next : StrictOrder 13 target.rows,
      ∃ label : CategoryOrder origin ≃o CategoryOrder next,
        label (12 : Fin 13) = (12 : Fin 13) := by
  unfold MarkedPermutationWitness.check at h
  split at h
  next target found =>
    obtain ⟨injective, pin, same⟩ := of_decide_eq_true (p := w.same target.rows) h
    have onto : Function.Surjective w.labels.get := Finite.surjective_of_injective injective
    have next : StrictOrder 13 target.rows := by
      constructor
      · intro x
        obtain ⟨a, rfl⟩ := onto x
        rw [← same a a]
        exact origin.irrefl a
      · intro x y z xy yz
        obtain ⟨a, rfl⟩ := onto x
        obtain ⟨b, rfl⟩ := onto y
        obtain ⟨c, rfl⟩ := onto z
        rw [← same a b] at xy
        rw [← same b c] at yz
        rw [← same a c]
        exact origin.trans a b c xy yz
    let label : CategoryOrder origin ≃o CategoryOrder next :=
      ⟨Equiv.ofBijective w.labels.get ⟨injective, onto⟩, fun {a b} => by
        change (w.labels.get a = w.labels.get b ∨
            strict target.rows (w.labels.get a).val (w.labels.get b).val = true) ↔
          (a = b ∨ strict w.source a.val b.val = true)
        rw [← same a b]
        exact or_congr injective.eq_iff Iff.rfl⟩
    exact ⟨target, List.mem_of_getElem? found, next, label, pin⟩
  next => simp at h

/-- Every row in a certified block has an exact marked order isomorphism
to the previously checked representative roster. -/
theorem witnessBlock_covers {data : List MarkedPermutationWitness}
    (checked : data.all MarkedPermutationWitness.check = true) {row : Rows}
    (present : row ∈ data.map MarkedPermutationWitness.source) (origin : StrictOrder 13 row) :
    ∃ target ∈ checkedCases, ∃ ord : StrictOrder 13 target.rows,
      ∃ label : CategoryOrder origin ≃o CategoryOrder ord,
        label (12 : Fin 13) = (12 : Fin 13) := by
  obtain ⟨w, member, rfl⟩ := List.mem_map.mp present
  exact w.check_sound (List.all_eq_true.mp checked w member) origin

#print axioms MarkedPermutationWitness.check_sound
#print axioms witnessBlock_covers

end FiniteTopology.DeepEightCatalogue