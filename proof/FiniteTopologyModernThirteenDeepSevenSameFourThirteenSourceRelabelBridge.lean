module

public import FiniteTopologyModernThirteenDeepSevenSameFirstAttachOrdinaryRelabelBridge
public import FiniteTopologyModernMarkedProfile
public import FiniteTopologyModernThirteenDeepSevenSameFourThirteenSourceRelabelType

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources

open Topology OrdinaryRelabelArithmetic

set_option linter.style.haveILetI false

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))
local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

/-- A source-side denial transfers through the checked relabeling for every
mark and every survivor endpoint. -/
theorem source_relabel_denies_deep_seven (ticket : Ticket 13) (passed : ticket.check = true)
    (source : StrictOrder 13 ticket.source) (pin : Fin 13)
    (denied : ∀ order : StrictOrder 13 ticket.target,
      ¬ OrderCategoryDepthAt (CategoryOrder order) 2 2 7 2)
    (goal depth : Nat) :
    ¬ HasAtlasProfile (ofRows source pin) 7 2 goal depth := by
  intro actual
  letI : Finite (ofRows source pin).Point := inferInstanceAs (Finite (Fin 13))
  obtain ⟨target,own,aligned⟩ := ticket.markedIso passed source pin
  letI : Finite (ofRows target (ticket.label.get pin)).Point := inferInstanceAs (Finite (Fin 13))
  letI : Fintype (ofRows target (ticket.label.get pin)).Point := inferInstanceAs (Fintype (Fin 13))
  letI : DecidableEq (ofRows target (ticket.label.get pin)).Point := inferInstanceAs (DecidableEq (Fin 13))
  have transferred := actual.of_orderIso (N := ofRows target (ticket.label.get pin)) own aligned
  exact denied target transferred.2.choose_spec.2.holds.2.1
 
structure SourceDenial where
  rows : Rows
  rejected : ∀ ord : StrictOrder 13 rows,
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2

def routeHasDenial (bank : Vector SourceDenial 108)
    (entry : ThirteenSourceRelabels.Route) : Bool :=
  decide ((bank.get entry.targetSlot).rows = entry.ticket.target)

theorem checkedSourceRoute_denied {bank : Vector SourceDenial 108}
    {entry : ThirteenSourceRelabels.Route}
    (agrees : routeHasDenial bank entry = true) (checked : entry.ticket.check = true)
    (order : StrictOrder 13 entry.ticket.source) (goal depth : Nat) :
    ¬ HasAtlasProfile (ofRows order entry.mark) 7 2 goal depth := by
  have rows : (bank.get entry.targetSlot).rows = entry.ticket.target :=
    of_decide_eq_true agrees
  exact source_relabel_denies_deep_seven entry.ticket checked order entry.mark
    (rows ▸ (bank.get entry.targetSlot).rejected) goal depth

#print axioms source_relabel_denies_deep_seven
#print axioms checkedSourceRoute_denied

end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources

