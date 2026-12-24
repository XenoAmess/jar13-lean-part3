module

public import FiniteTopologyTwelveDeepSixFourResidualSourceRoutes
public import FiniteTopologyTwelveDeepSixFourResidualSourceFirstCover
public import FiniteTopologyTwelveDeepSixFourResidualSourceOrdinary
public import FiniteTopologyLSCheckedPermutation
public import FiniteTopologyLSMarkedAtlasProfileCriterion

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixResidualSourceExclusions

open Topology

open FiniteTopology.TwelveOrdinarySevenBeatfulFirstEndPoints (FirstCoverRows)

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

theorem first_models_eq : firstModels = firstModelRows.toList := rfl
theorem ordinary_models_eq : ordinaryModels = ordinaryModelRows.toList := rfl

private theorem route_sound {route : Route} (tested : route.check = true) :
    route.bank[route.slot]? = some route.model ∧ route.model.length = route.raw.length ∧
      Isomorphic route.raw.length route.raw route.model := by
  simp only [Route.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at tested
  obtain ⟨⟨⟨⟨slot, width⟩, bound⟩, distinct⟩, compatible⟩ := tested
  let image : Fin route.raw.length → Fin route.raw.length :=
    fun i => ⟨route.image i, bound i i.isLt⟩
  have injective : Function.Injective image := by
    intro i j equal
    have same : route.image i = route.image j := congrArg Fin.val equal
    have compare := Bool.or_eq_true_iff.mp (distinct i i.isLt j j.isLt)
    exact Fin.ext (beq_iff_eq.mp (compare.resolve_left (by simp [same])))
  let perm := Equiv.ofBijective image ⟨injective, Finite.surjective_of_injective injective⟩
  exact ⟨slot, width, perm, fun i j => compatible i i.isLt j j.isLt⟩

private theorem order_of_isomorphic {n : Nat} {raw model : Rows}
    (source : StrictOrder n raw) (iso : Isomorphic n raw model) :
    StrictOrder n model := by
  obtain ⟨perm, compare⟩ := iso
  constructor
  · intro i
    obtain ⟨i, rfl⟩ := perm.surjective i
    rw [← compare i i]
    exact source.irrefl i
  · intro i j k ij jk
    obtain ⟨i, rfl⟩ := perm.surjective i
    obtain ⟨j, rfl⟩ := perm.surjective j
    obtain ⟨k, rfl⟩ := perm.surjective k
    rw [← compare i j] at ij
    rw [← compare j k] at jk
    rw [← compare i k]
    exact source.trans i j k ij jk

private theorem earlyAt {n : Nat} {row : Rows} (width : row.length = n)
    (model : StrictOrder n row) (listed : row ∈ firstModels) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder model) 1)) 2 := by
  subst n
  exact residual_first_covers row listed model

private theorem ordinaryAt {n : Nat} {row : Rows} (width : row.length = n)
    (model : StrictOrder n row) (listed : row ∈ ordinaryModels) :
    ¬ HasOrdinaryCategory (WithLowerSet (CategoryOrder model)) 6 := by
  subst n
  exact residual_no_ordinary_six row listed model

/-- Each row in the original source exclusions gives a contradiction to the deep-six source profile. -/
theorem excludes_deep_six {n : Nat} {row : Rows} (order : StrictOrder n row)
    (size : row.length = n) (nonempty : 0 < n) (listed : row ∈ rows)
    (before : OrderCategoryDepthAt (CategoryOrder order) 2 2 6 2) : False := by
  obtain ⟨route, inTable, rfl⟩ := List.mem_map.mp listed
  subst n
  have checked := List.all_eq_true.mp residual_routes_checked route inTable
  obtain ⟨within, width, sameOrder⟩ := route_sound checked
  let model := order_of_isomorphic order sameOrder
  have relabeling : Nonempty (CategoryOrder order ≃o CategoryOrder model) :=
    (isomorphic_iff_orderIso order model).mp sameOrder
  obtain ⟨iso⟩ := relabeling
  have member := route.model_mem within
  by_cases positive : route.first = true
  · have hit : route.model ∈ firstModels := by
      rw [first_models_eq]
      simpa only [Route.bank, ite_eq_left positive] using member
    have onModel := earlyAt width model hit
    let : Nonempty (CategoryOrder order) := ⟨⟨0, nonempty⟩⟩
    have early := onModel.of_homeomorph (lowerSetHomeomorph (iteratedSubdivision_congr iso 1))
    exact ((categoryDepthAt_two_iff_covers _ 6 2).mp before).2.2.2 1 (by decide) early
  · have hit : route.model ∈ ordinaryModels := by
      rw [ordinary_models_eq]
      simpa only [Route.bank, ite_eq_right positive] using member
    exact ordinaryAt width model hit
      (before.1.of_homeomorph (lowerSetHomeomorph iso.symm))

#print axioms first_models_eq
#print axioms ordinary_models_eq
#print axioms excludes_deep_six

end FiniteTopology.MarkedOrder.TwelveOrdinarySixResidualSourceExclusions
