module

public import ThirteenOneBeatOutcomeSupport
public import ThirteenOneBeatAnchoredShard06
public import ThirteenOneBeatAnchoredShard07
public import ThirteenOneBeatAnchoredShard08

public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.AnchoredLinks

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace C06

def entries : List RouteWitness := [⟨[8184, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2032],0,[2032, 3968, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8184, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3056],0,[2032, 3968, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩, ⟨[4088, 8184, 3968, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2032],1,[2032, 3968, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[4088, 8184, 3968, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3056],1,[2032, 3968, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩, ⟨[4088, 8184, 8064, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 8064, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[8184, 4088, 8064, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 8064, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[4088, 8184, 8064, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 8064, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩, ⟨[8184, 4088, 8064, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 8064, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩]

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C06.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C06.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C06.admits mark listed))

#print axioms covered

end C06

namespace C07

def entries : List RouteWitness := [⟨[8184, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1008],0,[1008, 3968, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8184, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1520],0,[1008, 3968, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11, 0]⟩, ⟨[8184, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2544],0,[1008, 3968, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 8, 10, 11, 9, 0]⟩, ⟨[4088, 8184, 3968, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1008],1,[1008, 3968, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[4088, 8184, 3968, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1520],1,[1008, 3968, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11, 0]⟩, ⟨[4088, 8184, 3968, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2544],1,[1008, 3968, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 8, 10, 11, 9, 0]⟩, ⟨[4088, 8184, 8064, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 512],9,[6136, 8064, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11]⟩, ⟨[8184, 4088, 8064, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 512],9,[6136, 8064, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11]⟩, ⟨[4088, 8184, 8064, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 8064, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[8184, 4088, 8064, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 8064, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[4088, 8184, 8064, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 8064, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩, ⟨[8184, 4088, 8064, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 8064, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩]

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C07.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C07.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C07.admits mark listed))

#print axioms covered

end C07

namespace C08

def entries : List RouteWitness := [⟨[8184, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 496],0,[496, 3968, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8184, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 752],0,[496, 3968, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11, 0]⟩, ⟨[8184, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 1264],0,[496, 3968, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11, 0]⟩, ⟨[8184, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 2288],0,[496, 3968, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 9, 10, 11, 8, 0]⟩, ⟨[4088, 8184, 3968, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 496],1,[496, 3968, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[4088, 8184, 3968, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 752],1,[496, 3968, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11, 0]⟩, ⟨[4088, 8184, 3968, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 1264],1,[496, 3968, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11, 0]⟩, ⟨[4088, 8184, 3968, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 2288],1,[496, 3968, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 9, 10, 11, 8, 0]⟩, ⟨[4088, 8184, 8064, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 256],8,[6136, 8064, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 12, 8, 9, 10, 11]⟩, ⟨[8184, 4088, 8064, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 256],8,[6136, 8064, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 12, 8, 9, 10, 11]⟩, ⟨[4088, 8184, 8064, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 512],9,[6136, 8064, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11]⟩, ⟨[8184, 4088, 8064, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 512],9,[6136, 8064, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11]⟩, ⟨[4088, 8184, 8064, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 8064, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[8184, 4088, 8064, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 8064, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[4088, 8184, 8064, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 8064, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩, ⟨[8184, 4088, 8064, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 8064, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩]

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C08.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C08.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C08.admits mark listed))

#print axioms covered

end C08

end ThirteenNoBeatLayout.OneBeatCore.AnchoredLinks
