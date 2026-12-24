module

public import ThirteenOneBeatRouteSupport

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology

structure RouteWitness where
  raw : Rows
  mark : Fin 12
  model : Rows
  relabel : List Nat

def RouteWitness.key (w : RouteWitness) : Fin 12 × Rows := (w.mark,w.raw)

def RouteWitness.verified (w : RouteWitness) : Bool :=
  orderCheck 13 w.model &&
    decide (OrderCoordinates w.raw w.model w.relabel) &&
    (ThirteenShallowEightSeven.labelFromCoords w.relabel w.mark.castSucc == 12)

theorem RouteWitness.sound (w : RouteWitness) (check : w.verified = true)
    (ord : StrictOrder 13 w.raw) :
    ∃ modelOrder : StrictOrder 13 w.model, ∃ iso : CategoryOrder ord ≃o CategoryOrder modelOrder,
      iso (show CategoryOrder ord from w.mark.castSucc) = (show CategoryOrder modelOrder from (12 : Fin 13)) := by
  obtain ⟨previous,markAgrees⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨wellFormed,coordinatesAgreed⟩ := Bool.and_eq_true_iff.mp previous
  let modelOrder : StrictOrder 13 w.model := orderCheck_sound wellFormed
  have relabel := of_decide_eq_true coordinatesAgreed
  exact ⟨modelOrder,orderIso_from_coordinates ord modelOrder relabel,(beq_iff_eq.mp markAgrees : ThirteenShallowEightSeven.labelFromCoords w.relabel w.mark.castSucc = (12 : Fin 13))⟩

theorem observed_entry_has_route {bank : List RouteWitness} {raw : Rows} {mark : Fin 12}
    {declared : List Rows} (through : declared.all (fun source => (bank.map RouteWitness.key).contains (mark,source)) = true)
    (seen : raw ∈ declared) :
    ∃ entry ∈ bank, entry.mark = mark ∧ entry.raw = raw := by
  obtain ⟨entry,member,agree⟩ :=
    List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp through raw seen))
  exact ⟨entry,member,congrArg Prod.fst agree,congrArg Prod.snd agree⟩

#print axioms RouteWitness.sound
#print axioms observed_entry_has_route

end ThirteenNoBeatLayout.OneBeatCore
