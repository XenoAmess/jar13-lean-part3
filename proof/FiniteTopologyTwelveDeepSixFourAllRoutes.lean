module

public import FiniteTopologyTwelveDeepSixFourRoutes00
public import FiniteTopologyTwelveDeepSixFourRoutes01
public import FiniteTopologyTwelveDeepSixFourRoutes02
public import FiniteTopologyTwelveDeepSixFourRoutes03
public import FiniteTopologyTwelveDeepSixFourRoutes04
public import FiniteTopologyTwelveDeepSixFourRoutes05
public import FiniteTopologyTwelveDeepSixFourRoutes06
public import FiniteTopologyTwelveDeepSixFourRoutes07
public import FiniteTopologyTwelveDeepSixFourRoutes08
public import FiniteTopologyTwelveDeepSixFourRoutes09
public import FiniteTopologyTwelveDeepSixFourRoutes10
public import FiniteTopologyTwelveDeepSixFourRoutes11
public import FiniteTopologyTwelveDeepSixFourRoutes12
public import FiniteTopologyTwelveDeepSixFourRoutes13
public import FiniteTopologyTwelveDeepSixFourRoutes14
public import FiniteTopologyTwelveDeepSixFourRoutes15

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour

def entries := routes00 ++ routes01 ++ routes02 ++ routes03 ++ routes04 ++ routes05 ++ routes06 ++ routes07 ++ routes08 ++ routes09 ++ routes10 ++ routes11 ++ routes12 ++ routes13 ++ routes14 ++ routes15

def sourceKeys : List (Rows × Nat) := entries.map Route.key

theorem entries_checked : entries.all Route.checked = true := by
  simp only [entries, List.all_append, routes00_checked, routes01_checked, routes02_checked, routes03_checked, routes04_checked, routes05_checked, routes06_checked, routes07_checked, routes08_checked, routes09_checked, routes10_checked, routes11_checked, routes12_checked, routes13_checked, routes14_checked, routes15_checked, Bool.true_and]

theorem address_count : sourceKeys.length = 856 := by
  rw [sourceKeys, List.length_map]
  decide +kernel

theorem marked_iso_of_source_key {row : Rows} (order : StrictOrder 12 row)
    (mark : CategoryOrder order) (member : (row,mark.val) ∈ sourceKeys) :
    ∃ model ∈ modelRows, ∃ modelOrder : StrictOrder 12 model,
      ∃ iso : CategoryOrder order ≃o CategoryOrder modelOrder, iso mark = Fin.last 11 :=
  marked_iso_of_entry entries_checked order mark member

#print axioms entries_checked
#print axioms address_count
#print axioms marked_iso_of_source_key
end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
