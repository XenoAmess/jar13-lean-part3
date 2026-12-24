module

public import FiniteTopologyModernThirteenDeepSevenSameThreeBeatProfileSupport

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenFiveTwo

open Topology DeepEightScreen WeakDeletionMaskedBeat

set_option linter.style.haveILetI false

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))
local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))
local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) (pin : Fin n) :
    Fintype {p : CategoryOrder ord // p ≠ pin} := inferInstanceAs (Fintype {p : Fin n // p ≠ pin})

theorem profile_along_row_iso {n m : Nat} {r s : Rows}
    (ord : StrictOrder n r) (model : StrictOrder m s)
    (labels : @OrderIso (CategoryOrder ord) (CategoryOrder model)
      ord.toPartialOrder.toLE model.toPartialOrder.toLE)
    {w c b j : Nat} (profile : OrderCategoryDepthAt (CategoryOrder model) w c b j) :
    OrderCategoryDepthAt (CategoryOrder ord) w c b j :=
  @OrderCategoryDepthAt.of_orderIso (CategoryOrder ord) (CategoryOrder model)
    ord.toPartialOrder (inferInstanceAs (Fintype (Fin n))) (inferInstanceAs (DecidableEq (Fin n)))
    model.toPartialOrder (inferInstanceAs (Fintype (Fin m))) (inferInstanceAs (DecidableEq (Fin m)))
    w c b j profile labels

private theorem profile_change_instances {P : Type*} [po : PartialOrder P]
    {f g : Fintype P} {d e : DecidableEq P} {w s b j : Nat}
    (profile : @OrderCategoryDepthAt P po f d w s b j) :
    @OrderCategoryDepthAt P po g e w s b j := by
  have sameF : f = g := Subsingleton.elim _ _
  have sameD : d = e := Subsingleton.elim _ _
  cases sameF
  cases sameD
  exact profile

theorem assemble_five_two {n : Nat} {r : Rows} (ord : StrictOrder n r) (pin : Fin n)
    (linked : orderComponentCount (CategoryOrder ord) = 1)
    (weak : maskedWeak (upperMasks n r) (lowerMasks n r) pin = true)
    {f : Fintype (CategoryOrder ord)} {d : DecidableEq (CategoryOrder ord)}
    {g : Fintype {p : CategoryOrder ord // p ≠ pin}}
    {e : DecidableEq {p : CategoryOrder ord // p ≠ pin}}
    (before : @OrderCategoryDepthAt (CategoryOrder ord) ord.toPartialOrder f d 2 2 7 2)
    (after : @OrderCategoryDepthAt {p : CategoryOrder ord // p ≠ pin}
      (@Subtype.partialOrder (CategoryOrder ord) ord.toPartialOrder _) g e 2 2 5 2) :
    HasAtlasProfile (ofRows ord pin) 7 2 5 2 := by
  letI : Fintype (ofRows ord pin).Point := inferInstanceAs (Fintype (Fin n))
  letI : DecidableEq (ofRows ord pin).Point := inferInstanceAs (DecidableEq (Fin n))
  have point := (weakWithin_iff_isWeakPoint ord pin).mp
    ((greedyWeakCheck_iff ord List.nodup_range (fun _ hx => List.mem_range.mp hx) pin).mp
      ((maskedWeak_iff ord pin).mp weak))
  exact ⟨by decide,inferInstance,linked,⟨inferInstance,inferInstance,point,
    profile_change_instances before,profile_change_instances after⟩⟩

#print axioms profile_along_row_iso
#print axioms assemble_five_two

end FiniteTopology.MarkedOrder.ThirteenDeepSevenFiveTwo
