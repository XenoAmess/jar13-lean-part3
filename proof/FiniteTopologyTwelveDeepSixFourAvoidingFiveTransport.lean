module

public import FiniteTopologyTwelveDeepSixFourAvoidingFive

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.AvoidingFive

/-- Pull back a split retract along a relabeling of the parent order. -/
def Witness.transport {source target : Rows} {sourceOrder : StrictOrder 11 source}
    {targetOrder : StrictOrder 11 target} (iso : CategoryOrder sourceOrder ≃o CategoryOrder targetOrder)
    (w : Witness) : Witness :=
  ⟨fun x => iso.symm (w.inclusion x), fun x => w.projection (iso x)⟩

theorem Witness.valid_transport {source target : Rows} {sourceOrder : StrictOrder 11 source}
    {targetOrder : StrictOrder 11 target} (iso : CategoryOrder sourceOrder ≃o CategoryOrder targetOrder)
    {w : Witness} {mark : Fin 11}
    (valid : w.Valid target (show Fin 11 from iso (show CategoryOrder sourceOrder from mark))) :
    (w.transport iso).Valid source mark := by
  obtain ⟨⟨entry, exit, fixed⟩, away⟩ := valid
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y le
    exact iso.symm.monotone (entry x y le)
  · intro x y le
    exact exit (iso x) (iso y) (iso.monotone le)
  · intro x
    let selected : CategoryOrder targetOrder := w.inclusion x
    have roundTrip := iso.apply_symm_apply selected
    exact (congrArg (fun z : CategoryOrder targetOrder => w.projection z) roundTrip).trans (fixed x)
  · intro x equal
    let selected : CategoryOrder targetOrder := w.inclusion x
    have moved := congrArg iso equal
    exact away x ((iso.apply_symm_apply selected).symm.trans moved)

/-- Two transports from the same orbit representative move an existing witness
to any mark in that orbit. -/
theorem Witness.valid_of_same_orbit {row : Rows} {order : StrictOrder 11 row}
    {anchor first second : Fin 11}
    (toFirst toSecond : CategoryOrder order ≃o CategoryOrder order)
    (hitsFirst : toFirst anchor = first) (hitsSecond : toSecond anchor = second)
    {w : Witness} (valid : w.Valid row second) : ∃ moved : Witness, moved.Valid row first := by
  let move := toFirst.symm.trans toSecond
  have inverse : toFirst.symm first = anchor :=
    (congrArg toFirst.symm hitsFirst.symm).trans
      (toFirst.symm_apply_apply (show CategoryOrder order from anchor))
  have moves : move first = second := by
    exact (congrArg toSecond inverse).trans hitsSecond
  exact ⟨w.transport move, Witness.valid_transport move (moves.symm ▸ valid)⟩

#print axioms Witness.valid_transport
#print axioms Witness.valid_of_same_orbit

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.AvoidingFive
