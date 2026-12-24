module

public import FiniteTopologyFirstLossTripleFold
public import FiniteTopologyFirstLossInsertion

@[expose] public section

namespace FiniteTopology.FirstLossTriples
open Topology FirstLossMeet FirstLossMeet.Enlarged
set_option autoImplicit false
set_option maxHeartbeats 4200000
universe u
variable {Y : Type u} [PartialOrder Y]

def AllRetract (R : Type u) [PartialOrder R] : Prop :=
  ∀ (P : Type u) [PartialOrder P] [Finite P] (x : P),
    ({z : P // z ≠ x} ≃o R) → IsWeakPoint x →
    ∃ r : P →o {z : P // z ≠ x}, ∀ z : {z : P // z ≠ x}, r z.val = z

theorem reverse_all (h : AllRetract Y) : AllRetract Yᵒᵈ := by
  intro P order fin x f weak
  obtain ⟨r,fix⟩ := h Pᵒᵈ (OrderDual.toDual x) f.dual ((isWeakPoint_orderDual_iff x).mpr weak)
  exact ⟨⟨fun z => r z,fun _ _ le => r.monotone le⟩,fix⟩

/-- Represent the old points by principal lower ideals and the new
point by the given lower ideal itself. A retraction determines its supremum. -/
theorem necessary [Finite Y] (universal : AllRetract Y) : Suprema Y := by
  classical
  intro S lower contractible
  by_contra missing
  have notPrincipal (y : Y) (eq : {z : Y | S z} = Set.Iic y) : False := by
    apply missing
    refine ⟨y,?_,?_⟩
    · intro z sz
      exact show z ∈ Set.Iic y by rw [← eq]; exact sz
    · intro v upper
      exact upper y (show y ∈ {z : Y | S z} by rw [eq]; exact le_rfl)
  let send : Option Y → Enlarged Y
    | none => extra
    | some y => incl y
  have ontoSend : Function.Surjective send := by
    rintro (_ | y)
    · exact ⟨none,rfl⟩
    · exact ⟨some y,rfl⟩
  let _ : Finite (Enlarged Y) := Finite.of_surjective send ontoSend
  let f : Enlarged Y → Set Y
    | extra => {z | S z}
    | incl y => Set.Iic y
  have inj : Function.Injective f := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact False.elim (notPrincipal b h)
    · exact False.elim (notPrincipal a h.symm)
    · have same : Set.Iic a = Set.Iic b := h
      exact congrArg incl (le_antisymm (show a ∈ Set.Iic b by rw [← same]; exact le_rfl)
        (show b ∈ Set.Iic a by rw [same]; exact le_rfl))
  let _ : PartialOrder (Enlarged Y) := PartialOrder.lift f inj
  have old (a b : Y) : (incl a : Enlarged Y) ≤ incl b ↔ a ≤ b := by
    change Set.Iic a ⊆ Set.Iic b ↔ _
    exact ⟨fun h => h (show a ∈ Set.Iic a from le_rfl),fun h _ g => le_trans g h⟩
  have upper (a : Y) : (extra : Enlarged Y) ≤ incl a ↔ ∀ z, S z → z ≤ a := by
    change {z : Y | S z} ⊆ Set.Iic a ↔ _
    exact ⟨fun h _ g => h g,fun h _ g => h _ g⟩
  have under (a : Y) : (incl a : Enlarged Y) < extra ↔ S a := by
    rw [lt_iff_le_not_ge]
    change ((Set.Iic a ⊆ {z | S z}) ∧ _) ↔ _
    refine ⟨fun h => h.1 (show a ∈ Set.Iic a from le_rfl),fun h => ⟨fun _ g => lower g h,?_⟩⟩
    exact fun v => notPrincipal a (Set.Subset.antisymm v (fun _ g => lower g h))
  let x : Enlarged Y := extra
  let g (a : Y) : {z : Enlarged Y // z ≠ x} := ⟨incl a,by simp [x]⟩
  have onto : Function.Surjective g := by
    rintro ⟨_|a,h⟩
    · exact False.elim (h rfl)
    · exact ⟨a,rfl⟩
  let lab : Y ≃o {z : Enlarged Y // z ≠ x} :=
    ⟨Equiv.ofBijective g ⟨fun _ _ h => Enlarged.incl.inj (congrArg Subtype.val h),onto⟩,
      fun {a b} => old a b⟩
  let l (a : {z : Y // S z}) : {z : Enlarged Y // z < x} :=
    ⟨incl a.val,(under a.val).mpr a.property⟩
  have all : Function.Surjective l := by
    rintro ⟨_|a,h⟩
    · exact False.elim (lt_irrefl x h)
    · exact ⟨⟨a,(under a).mp h⟩,rfl⟩
  let labels : {z : Y // S z} ≃o {z : Enlarged Y // z < x} :=
    ⟨Equiv.ofBijective l ⟨fun _ _ h => Subtype.ext (Enlarged.incl.inj (congrArg Subtype.val h)),all⟩,
      fun {a b} => old a.val b.val⟩
  obtain ⟨r,fix⟩ := universal (Enlarged Y) x lab.symm
    (Or.inl ((upperSetHomeomorph labels).contractibleSpace_iff.mp contractible))
  obtain ⟨y,eq⟩ := onto (r x)
  apply missing
  refine ⟨y,?_,?_⟩
  · intro z sz
    have le : r (g z).val ≤ r x := r.monotone (under z |>.mpr sz).le
    rw [fix,← eq] at le
    exact (old z y).mp le
  · intro z allBelow
    have le : r x ≤ r (g z).val := r.monotone ((upper z).mpr allBelow)
    rw [fix,← eq] at le
    exact (old y z).mp le

/-- All weak one-point extensions retract precisely when all
contractible lower ideals have suprema and the dual condition holds. -/
theorem all_iff [Finite Y] : AllRetract Y ↔ Suprema Y ∧ Suprema Yᵒᵈ :=
  ⟨fun h => ⟨necessary h,necessary (reverse_all h)⟩,
    fun h _ _ _ _ f weak => retract (interpolate f weak h.1 h.2)⟩

#print axioms reverse_all
#print axioms necessary
#print axioms all_iff
end FiniteTopology.FirstLossTriples