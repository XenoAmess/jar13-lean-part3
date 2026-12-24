module

public import FiniteTopologyModernThirteenDeepSevenSameCore11Peak7Models

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.Core11Peak7

open Topology DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 45000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))
local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

def relabel20 : List Relabel := [
  ⟨⟨[2040, 2040, 2032, 2016, 0, 0, 0, 0, 0, 0, 0], ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩, 105⟩, #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩]

theorem relabel20_checked : relabel20.all Relabel.check = true := by decide +kernel

#print axioms relabel20_checked

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.Core11Peak7
