module

public import ThirteenOneBeatOutcomeSupport
public import ThirteenOneBeatAnchoredShard00
public import ThirteenOneBeatAnchoredShard01
public import ThirteenOneBeatAnchoredShard02

public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.AnchoredLinks

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace C00

def entries : List RouteWitness := [⟨[8184, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2032],0,[2032, 3072, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8184, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3056],0,[2032, 3072, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩, ⟨[4088, 8184, 3072, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2032],1,[2032, 3072, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[4088, 8184, 3072, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3056],1,[2032, 3072, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩, ⟨[4088, 8184, 7168, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 7168, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[8184, 4088, 7168, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 7168, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[4088, 8184, 7168, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 7168, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩, ⟨[8184, 4088, 7168, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 7168, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩]

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C00.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C00.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C00.admits mark listed))

#print axioms covered

end C00

namespace C01

def entries : List RouteWitness := [⟨[8184, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2032],0,[2032, 3584, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8184, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3056],0,[2032, 3584, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩, ⟨[4088, 8184, 3584, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2032],1,[2032, 3584, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[4088, 8184, 3584, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3056],1,[2032, 3584, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩, ⟨[4088, 8184, 7680, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 7680, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[8184, 4088, 7680, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 7680, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[4088, 8184, 7680, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 7680, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩, ⟨[8184, 4088, 7680, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 7680, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩]

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C01.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C01.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C01.admits mark listed))

#print axioms covered

end C01

namespace C02

def entries : List RouteWitness := [⟨[8184, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1008],0,[1008, 3584, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8184, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1520],0,[1008, 3584, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11, 0]⟩, ⟨[8184, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2544],0,[1008, 3584, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 2, 1, 3, 4, 5, 6, 7, 8, 10, 11, 9, 0]⟩, ⟨[4088, 8184, 3584, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1008],1,[1008, 3584, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[4088, 8184, 3584, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1520],1,[1008, 3584, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11, 0]⟩, ⟨[4088, 8184, 3584, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2544],1,[1008, 3584, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[2, 12, 1, 3, 4, 5, 6, 7, 8, 10, 11, 9, 0]⟩, ⟨[4088, 8184, 7680, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 512],9,[6136, 7680, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11]⟩, ⟨[8184, 4088, 7680, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 512],9,[6136, 7680, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11]⟩, ⟨[4088, 8184, 7680, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 7680, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[8184, 4088, 7680, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 7680, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[4088, 8184, 7680, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 7680, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩, ⟨[8184, 4088, 7680, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 7680, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩]

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C02.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C02.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C02.admits mark listed))

#print axioms covered

end C02

end ThirteenNoBeatLayout.OneBeatCore.AnchoredLinks
