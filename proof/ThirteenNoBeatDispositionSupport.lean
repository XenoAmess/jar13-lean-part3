module

public import ThirteenNoBeatVariableMarkLink
public import ThirteenNoBeatLayoutChecker
public import ThirteenShallowEightSevenClassifiedRoster

@[expose] public section

namespace ThirteenNoBeatLayout

open FiniteTopology Topology

structure NormalKey where
  a : Nat
  b : Nat
  masks : List Nat
  mark : Fin 13
  deriving DecidableEq

def ChartOrder (key : NormalKey) : Rows := orderedRows key.a key.b key.masks

def PositiveRoute (key : NormalKey) (bank : List Rows) : Prop :=
  ∀ ord : StrictOrder 13 (ChartOrder key),
    MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord key.mark) 8 1 7 1 →
    ∃ row ∈ bank, ∃ other : StrictOrder 13 row, ∃ labels : CategoryOrder ord ≃o CategoryOrder other,
      labels key.mark = (show CategoryOrder other from (12 : Fin 13))

theorem route_from_coordinates {key : NormalKey} {row : Rows} {bank : List Rows} {p : List Nat}
    (order : StrictOrder 13 row) (member : row ∈ bank)
    (coordinateCheck : OrderCoordinates (ChartOrder key) row p)
    (markCheck : ThirteenShallowEightSeven.labelFromCoords p key.mark = 12) :
    PositiveRoute key bank := by
  intro ord profile
  refine ⟨row,member,order,orderIso_from_coordinates ord order coordinateCheck,?_⟩
  exact markCheck

theorem route_from_excluded_coordinates {key : NormalKey} {row : Rows} {bank : List Rows} {p : List Nat}
    (order : StrictOrder 13 row) (excluded : row ∈ ThirteenShallowEightSeven.excludedRows)
    (coordinateCheck : OrderCoordinates (ChartOrder key) row p)
    (markCheck : ThirteenShallowEightSeven.labelFromCoords p key.mark = 12) :
    PositiveRoute key bank := by
  intro ord profile
  let labels := orderIso_from_coordinates ord order coordinateCheck
  letI : Finite (MarkedOrder.ofRows order 12).Point := inferInstanceAs (Finite (Fin 13))
  have moved := MarkedOrder.HasAtlasProfile.of_orderIso
    (M := MarkedOrder.ofRows ord key.mark) (N := MarkedOrder.ofRows order 12) labels markCheck profile
  exact False.elim (ThirteenShallowEightSeven.excluded_rows_negative excluded order moved)

#print axioms route_from_coordinates
#print axioms route_from_excluded_coordinates

end ThirteenNoBeatLayout
