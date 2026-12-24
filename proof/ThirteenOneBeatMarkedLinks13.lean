module

public import ThirteenOneBeatOutcomeSupport
public import ThirteenOneBeatAnchoredShard43
public import ThirteenOneBeatAnchoredShard44
public import ThirteenOneBeatAnchoredShard45

public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.AnchoredLinks

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace C43

def entries : List RouteWitness := []

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C43.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C43.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C43.admits mark listed))

#print axioms covered

end C43

namespace C44

def entries : List RouteWitness := []

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C44.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C44.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C44.admits mark listed))

#print axioms covered

end C44

namespace C45

def entries : List RouteWitness := []

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C45.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C45.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C45.admits mark listed))

#print axioms covered

end C45

end ThirteenNoBeatLayout.OneBeatCore.AnchoredLinks
