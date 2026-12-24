module

public import FiniteTopologyLSMarkedThirteenDualPathModernAtlasClosure
public import FiniteTopologyLSMarkedThirteenDualPathModernEndpointAlignment
public import FiniteTopologyLSMarkedThirteenDualOneOutsiderModernClosed

@[expose] public section

/-! No actual non-diagonal connected weak-two atlas entry at thirteen
points has a marked-irreducible source and two contractible strict links. -/

namespace FiniteTopology.MarkedOrder.ThirteenDualPath

open Topology

theorem no_actual_thirteen_profile_with_two_contractible_links
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13)
    (irreducible : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (lower : ContractibleSpace (WithUpperSet {y : M.Point // y < M.mark}))
    (upper : ContractibleSpace (WithUpperSet {y : M.Point // M.mark < y})) :
    ¬ HasAtlasProfile M a i b j := by
  intro actual
  obtain ⟨fiveLower,fiveUpper,twoOutside⟩ :=
    ThirteenDualOneOutsider.five_five_of_actual_two_contractible_links M size actual irreducible lower upper
  exact exclude_actual_five_five_of_checked_endpoints endpoint_aligned M size actual irreducible
    lower upper fiveLower fiveUpper twoOutside

/-- In this actual atlas stratum the weak mark has exactly one contractible
strict link. -/
theorem exactly_one_contractible_strict_link
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irreducible : NoSameColorBeat (fun y : M.Point => y = M.mark)) :
    let Below := ContractibleSpace (WithUpperSet {y : M.Point // y < M.mark})
    let Above := ContractibleSpace (WithUpperSet {y : M.Point // M.mark < y})
    (Below ∧ ¬ Above) ∨ (Above ∧ ¬ Below) := by
  classical
  let _ : Fintype M.Point := Fintype.ofFinite _
  have noBoth {l : ContractibleSpace (WithUpperSet {y : M.Point // y < M.mark})}
      {u : ContractibleSpace (WithUpperSet {y : M.Point // M.mark < y})} : False :=
    no_actual_thirteen_profile_with_two_contractible_links M size irreducible l u actual
  obtain ⟨_,_,_,endpoints⟩ := actual
  obtain ⟨weak,_,_⟩ := endpoints.holds
  rcases weak with lower | upper
  · exact Or.inl ⟨lower,fun upper => noBoth (l := lower) (u := upper)⟩
  · exact Or.inr ⟨upper,fun lower => noBoth (l := lower) (u := upper)⟩

#print axioms exactly_one_contractible_strict_link


#print axioms no_actual_thirteen_profile_with_two_contractible_links

end FiniteTopology.MarkedOrder.ThirteenDualPath
