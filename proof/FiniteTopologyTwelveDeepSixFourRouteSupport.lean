module

public import FiniteTopologyTwelveDeepSixFourGeometry
public import FiniteTopologyTwelveSevenReducibleRouteSupport

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour

open TwelveOrdinarySevenRegrowth436

structure Route where
  row : Rows
  mark : Fin 12
  model : Rows
  permutation : List Nat

def Route.key (entry : Route) : Rows × Nat := (entry.row, entry.mark.val)

def Route.checked (entry : Route) : Bool :=
  modelRows.contains entry.model &&
    checkedMarkedPermutation entry.row entry.model entry.mark (Fin.last 11) entry.permutation

theorem marked_iso_of_entry {entries : List Route} (valid : entries.all Route.checked = true)
    {row : Rows} (order : StrictOrder 12 row) (mark : CategoryOrder order)
    (member : (row,mark.val) ∈ entries.map Route.key) :
    ∃ model ∈ modelRows, ∃ modelOrder : StrictOrder 12 model,
      ∃ iso : CategoryOrder order ≃o CategoryOrder modelOrder, iso mark = Fin.last 11 := by
  obtain ⟨entry, present, key⟩ := List.mem_map.mp member
  have rowEq : entry.row = row := congrArg Prod.fst key
  have markEq : entry.mark = mark := Fin.ext (congrArg Prod.snd key)
  obtain ⟨hit, relabel⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid _ present)
  have found := List.contains_iff_mem.mp hit
  obtain ⟨p, mem, same⟩ := List.mem_map.mp found
  have orderExists : ∃ o : StrictOrder 12 entry.model, True := by
    rw [← same]
    obtain ⟨o, _⟩ := checked_geometry mem
    exact ⟨o, trivial⟩
  obtain ⟨modelOrder, _⟩ := orderExists
  rw [rowEq, markEq] at relabel
  obtain ⟨iso, pin⟩ := orderIso_of_checkedMarkedPermutation order modelOrder relabel
  exact ⟨entry.model, found, modelOrder, iso, pin⟩

#print axioms marked_iso_of_entry
end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
