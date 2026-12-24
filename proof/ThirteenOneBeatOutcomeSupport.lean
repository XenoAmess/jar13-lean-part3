module

public import ThirteenOneBeatTargetDispositions
public import ThirteenOneBeatRouteWitness

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology Topology

def RouteBankOutcome (mark : Fin 12) (raw : Rows) : Prop :=
  ∀ ord : StrictOrder 13 raw,
    MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 7 1 →
      ∃ rep ∈ oneBeatCatalogueRows, ∃ target : StrictOrder 13 rep,
        ∃ e : CategoryOrder ord ≃o CategoryOrder target,
          e (show CategoryOrder ord from mark.castSucc) = (show CategoryOrder target from (12 : Fin 13))

theorem outcome_of_link {raw : Rows} {mark : Fin 12} {bank : List RouteWitness}
    (verified : bank.all RouteWitness.verified = true)
    (models : bank.all (fun link => ruledModels.contains link.model) = true)
    (seen : ∃ entry ∈ bank, entry.mark = mark ∧ entry.raw = raw) :
    RouteBankOutcome mark raw := by
  obtain ⟨entry,inBank,rfl,rfl⟩ := seen
  intro ord profile
  have passed := List.all_eq_true.mp verified entry inBank
  have listed := List.contains_iff_mem.mp (List.all_eq_true.mp models entry inBank)
  obtain ⟨newOrder, iso, pin⟩ := entry.sound passed ord
  letI : Finite (MarkedOrder.ofRows newOrder 12).Point := inferInstanceAs (Finite (Fin 13))
  have moved := MarkedOrder.HasAtlasProfile.of_orderIso
    (M := MarkedOrder.ofRows ord entry.mark.castSucc) (N := MarkedOrder.ofRows newOrder 12) iso pin profile
  exact ⟨entry.model,realized_of_ruled_model listed newOrder moved,newOrder,iso,pin⟩

#print axioms outcome_of_link

end ThirteenNoBeatLayout.OneBeatCore
