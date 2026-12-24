module

public import FiniteTopologyFirstLossMeetCriterion
public import FiniteTopologyObstructionHeightCloseDual

@[expose] public section

namespace FiniteTopology.FirstLossMeet
open Topology
set_option autoImplicit false
set_option maxHeartbeats 4800000
universe u

def AdmitsInsertion (Y : Type u) [PartialOrder Y] : Prop :=
  ∃ (P : Type u) (_ : PartialOrder P) (_ : Finite P) (x : P),
    Nonempty (Y ≃o {z : P // z ≠ x}) ∧ IsWeakPoint x ∧ ¬ (UpBeat x ∨ DownBeat x)

variable {Y : Type u} [PartialOrder Y]

theorem reverse_insertion (h : AdmitsInsertion Yᵒᵈ) : AdmitsInsertion Y := by
  obtain ⟨P,inst,fin,x,⟨f⟩,weak,free⟩ := h
  exact ⟨Pᵒᵈ,inferInstance,inferInstance,OrderDual.toDual x,⟨f.dual⟩,
    (isWeakPoint_orderDual_iff x).mpr weak,fun beats => free beats.symm⟩

inductive Enlarged (X : Type u) where
  | extra
  | incl (x : X)
open Enlarged

/-- In the constructed order the new point is maximal. The second
coordinate of the embedding keeps it distinct from every old point. -/
theorem insert_maximum [Finite Y] (pair : HasMeet Y) : AdmitsInsertion Y := by
  classical
  obtain ⟨S,lower,contractible,noTop⟩ := lower_ideal_iff.mp pair
  let send : Option Y → Enlarged Y
    | none => extra
    | some y => incl y
  have ontoSend : Function.Surjective send := by
    rintro (_ | y)
    · exact ⟨none,rfl⟩
    · exact ⟨some y,rfl⟩
  let _ : Finite (Enlarged Y) := Finite.of_surjective send ontoSend
  let f : Enlarged Y → Set Y × Bool
    | extra => ({z | S z},true)
    | incl y => (Set.Iic y,false)
  have inj : Function.Injective f := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact False.elim (Bool.noConfusion (show true = false from congrArg Prod.snd h))
    · exact False.elim (Bool.noConfusion (show false = true from congrArg Prod.snd h))
    · have same : Set.Iic a = Set.Iic b := congrArg Prod.fst h
      exact congrArg incl (le_antisymm (show a ∈ Set.Iic b by rw [← same]; exact le_rfl)
        (show b ∈ Set.Iic a by rw [same]; exact le_rfl))
  let _ : PartialOrder (Enlarged Y) := PartialOrder.lift f inj
  have old (a b : Y) : (incl a : Enlarged Y) ≤ incl b ↔ a ≤ b := by
    change (Set.Iic a ⊆ Set.Iic b ∧ false ≤ false) ↔ _
    exact ⟨fun h => h.1 (show a ∈ Set.Iic a from le_rfl),
      fun h => ⟨fun _ g => le_trans g h,le_rfl⟩⟩
  have notUp (a : Y) : ¬ (extra : Enlarged Y) ≤ incl a := by
    change ¬ (_ ∧ true ≤ false)
    exact fun h => (by decide : ¬ true ≤ false) h.2
  have under (a : Y) : (incl a : Enlarged Y) < extra ↔ S a := by
    rw [lt_iff_le_not_ge]
    change ((Set.Iic a ⊆ {z | S z} ∧ false ≤ true) ∧ _) ↔ _
    exact ⟨fun h => h.1.1 (show a ∈ Set.Iic a from le_rfl),
      fun h => ⟨⟨fun _ g => lower g h,by decide⟩,notUp a⟩⟩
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
  refine ⟨Enlarged Y,inferInstance,inferInstance,x,⟨lab⟩,Or.inl
    ((upperSetHomeomorph labels).contractibleSpace_iff.mp
      ((contractible_upperSet_iff_lowerSet _).mpr contractible)),?_⟩
  rintro (⟨_|a,h,_⟩ | ⟨a,ax,last⟩)
  · exact lt_irrefl x h
  · exact notUp a h.le
  · obtain ⟨b,hb⟩ := all ⟨a,ax⟩
    apply noTop b
    intro z
    apply labels.le_iff_le.mp
    change l z ≤ l b
    rw [hb]
    exact last (l z).val (l z).property

/-- A finite order occurs after a weak non-beat deletion exactly when
two incomparable points have a meet or two have a join. -/
theorem insertion_iff [Finite Y] :
    AdmitsInsertion Y ↔ HasMeet Y ∨ HasMeet Yᵒᵈ := by
  constructor
  · rintro ⟨P,inst,fin,x,⟨f⟩,weak,free⟩
    exact (weak_nonbeat weak free).imp (transport f.symm) (transport f.symm.dual)
  · exact fun h => h.elim insert_maximum (fun p => reverse_insertion (insert_maximum p))

#print axioms reverse_insertion
#print axioms insert_maximum
#print axioms insertion_iff
end FiniteTopology.FirstLossMeet