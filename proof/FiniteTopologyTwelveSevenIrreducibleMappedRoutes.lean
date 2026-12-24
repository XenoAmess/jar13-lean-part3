module

public import FiniteTopologyTwelveSevenIrreducibleRouteBlock00
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock01
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock02
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock03
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock04
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock05
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock06
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock07
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock08
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock09
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock10
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock11
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock12
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock13
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock14
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock15
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock16
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock17
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock18
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock19
public import FiniteTopologyTwelveSevenIrreducibleRouteBlock20

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth.IrreducibleRoutes

set_option maxHeartbeats 0
set_option maxRecDepth 32000

def mapped : List Item :=
  routes00 ++
  routes01 ++
  routes02 ++
  routes03 ++
  routes04 ++
  routes05 ++
  routes06 ++
  routes07 ++
  routes08 ++
  routes09 ++
  routes10 ++
  routes11 ++
  routes12 ++
  routes13 ++
  routes14 ++
  routes15 ++
  routes16 ++
  routes17 ++
  routes18 ++
  routes19 ++
  routes20

theorem mapped_count : mapped.length = 630 := by decide +kernel

theorem mapped_all : ∀ e ∈ mapped, Realizes e := by
  simp only [mapped, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨routes00_sound, routes01_sound⟩, routes02_sound⟩, routes03_sound⟩, routes04_sound⟩, routes05_sound⟩, routes06_sound⟩, routes07_sound⟩, routes08_sound⟩, routes09_sound⟩, routes10_sound⟩, routes11_sound⟩, routes12_sound⟩, routes13_sound⟩, routes14_sound⟩, routes15_sound⟩, routes16_sound⟩, routes17_sound⟩, routes18_sound⟩, routes19_sound⟩, routes20_sound⟩

#print axioms mapped_count
#print axioms mapped_all

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth.IrreducibleRoutes
