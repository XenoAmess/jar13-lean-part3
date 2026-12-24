module

public import FiniteTopologyDeepEightTargetCore
public import FiniteTopologyModernMarkedCatalogue

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open DeepEightScreen Topology

set_option maxHeartbeats 0
set_option linter.style.haveILetI false

local instance {size : Nat} {rows : Rows} (ord : StrictOrder size rows) :
    Fintype (CategoryOrder ord) := inferInstanceAs (Fintype (Fin size))

local instance {size : Nat} {rows : Rows} (ord : StrictOrder size rows) :
    DecidableEq (CategoryOrder ord) := inferInstanceAs (DecidableEq (Fin size))

private noncomputable def activeRowsIso {n m : Nat} {src target : Rows}
    (source : StrictOrder n src) (destination : StrictOrder m target)
    (active : List Nat) (labels : Vector (Fin n) m)
    (unique : Function.Injective labels.get)
    (covers : (List.ofFn fun i => (labels.get i).val).Perm active)
    (comparisons : ∀ i j : Fin m, strict target i j = strict src (labels.get i) (labels.get j)) :
    @OrderIso (CategoryOrder destination) (ActiveVertices n active)
      destination.toPartialOrder.toLE (activeOrder source active).toLE := by
  let e (i : CategoryOrder destination) : ActiveVertices n active :=
    ⟨labels.get i,covers.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩
  have injective : Function.Injective e := fun a b same =>
    unique (congrArg Subtype.val same)
  have surjective : Function.Surjective e := by
    intro x
    obtain ⟨i,found⟩ := List.mem_ofFn.mp (covers.mem_iff.mpr x.property)
    exact ⟨i,Subtype.ext (Fin.ext found)⟩
  refine ⟨Equiv.ofBijective e ⟨injective,surjective⟩,?_⟩
  intro i j
  change labels.get i = labels.get j ∨ strict src (labels.get i) (labels.get j) = true ↔
    i = j ∨ strict target (show Fin m from i) (show Fin m from j) = true
  have compared := comparisons (show Fin m from i) (show Fin m from j)
  exact or_congr unique.eq_iff (Iff.of_eq (congrArg (fun q : Bool => q = true) compared.symm))

/-- An order relabeling into the surviving vertices of the deterministic beat reduction. -/
structure CheckedGreedyCoreRoute {n m : Nat} (source target : Rows) (active : List Nat) (steps : Nat) where
  labels : Vector (Fin n) m
  unique : ∀ i j, labels.get i = labels.get j → i = j
  covers : (List.ofFn fun i => (labels.get i).val).Perm (greedyCoreLabels source steps active)
  compares : ∀ i j : Fin m, strict target i j = strict source (labels.get i) (labels.get j)

theorem CheckedGreedyCoreRoute.profile {n m : Nat} {r q : Rows} {active : List Nat} {steps : Nat}
    (route : CheckedGreedyCoreRoute (n := n) (m := m) r q active steps)
    (source : StrictOrder n r) (target : StrictOrder m q)
    (unique : active.Nodup) (bounded : ∀ x ∈ active, x < n)
    {w s ordinary depth : Nat}
    (profile : profileOnLabels source active w s ordinary depth) :
    OrderCategoryDepthAt (CategoryOrder target) w s ordinary depth := by
  let survivors := greedyCoreLabels r steps active
  letI : PartialOrder (ActiveVertices n survivors) := activeOrder source survivors
  let label := activeRowsIso source target survivors route.labels (fun _ _ h => route.unique _ _ h)
    route.covers route.compares
  have carried := greedyCoreLabels_preserves_profile source steps unique bounded profile
  exact carried.of_orderIso label

/-- Check a target profile once per ordinary core and transport it to all matched marked rows. -/
theorem actual_survivor_profile_of_core_route {m : Nat} {r q : Rows}
    (source : StrictOrder 13 r) (target : StrictOrder m q) (pin : Fin 13)
    (route : CheckedGreedyCoreRoute (n := 13) (m := m) r q (survivorLabels pin) 12)
    (actual : HasAtlasProfile (ofRows source pin) 7 2 7 1) :
    OrderCategoryDepthAt (CategoryOrder target) 2 2 7 1 := by
  classical
  let _ : Fintype (ofRows source pin).Point := inferInstanceAs (Fintype (Fin 13))
  let active := survivorLabels pin
  letI : PartialOrder (ActiveVertices 13 active) := activeOrder source active
  have unique : active.Nodup := List.nodup_range.erase _
  have bounded : ∀ x ∈ active, x < 13 := fun _ h => List.mem_range.mp (List.mem_of_mem_erase h)
  have after := actual.2.choose_spec.2.holds.2.2
  exact route.profile source target unique bounded (after.of_orderIso (survivorOrderIso source pin))

#print axioms CheckedGreedyCoreRoute.profile
#print axioms actual_survivor_profile_of_core_route

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
