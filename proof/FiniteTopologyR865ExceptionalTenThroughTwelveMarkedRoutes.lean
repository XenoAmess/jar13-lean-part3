module

public import FiniteTopologyR865ExceptionalTenOriginalMarkedRoutes

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts

open ThirteenExceptionalTenCoreMarkCheck

def throughTwelveRoutes : List Route :=
  routes.filter fun route => decide (route.width ≤ 12)

theorem throughTwelveRouteKeys_iff {n : Nat} {row : Rows} (small : n ≤ 12) :
    (n,row) ∈ Route.keys throughTwelveRoutes ↔ (n,row) ∈ Route.keys routes := by
  constructor
  · intro present
    obtain ⟨route, checked, equal⟩ := List.mem_map.mp present
    exact List.mem_map.mpr ⟨route, (List.mem_filter.mp checked).1, equal⟩
  · intro present
    obtain ⟨route, checked, equal⟩ := List.mem_map.mp present
    have width : route.width = n := congrArg Prod.fst equal
    have retained : route ∈ throughTwelveRoutes :=
      List.mem_filter.mpr ⟨checked, by simpa only [decide_eq_true_eq, width] using small⟩
    exact List.mem_map.mpr ⟨route, retained, equal⟩

theorem markedCutCheck_throughTwelveRoutes {n : Nat} {row : Rows} (small : n + 1 ≤ 12) :
    markedCutCheck n (Route.keys throughTwelveRoutes) row =
      markedCutCheck n (Route.keys routes) row := by
  have member (r : Rows) :
      (Route.keys throughTwelveRoutes).contains (n + 1,r) =
      (Route.keys routes).contains (n + 1,r) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [List.contains_iff_mem] using (throughTwelveRouteKeys_iff (row := r) small)
  simp only [markedCutCheck, member]

#print axioms markedCutCheck_throughTwelveRoutes
end FiniteTopology.ThirteenExceptionalTenCoreMarkedCuts