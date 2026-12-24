module

public import ThirteenOneBeatOutcomeSupport
public import ThirteenOneBeatAnchoredShard22
public import ThirteenOneBeatAnchoredShard23
public import ThirteenOneBeatAnchoredShard24

public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.AnchoredLinks

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace C22

def entries : List RouteWitness := [⟨[8184, 3848, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2032],0,[2032, 3848, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8184, 3848, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3056],0,[2032, 3848, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩, ⟨[4088, 7944, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1792],1,[1792, 4080, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3849],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[4088, 7944, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2816],1,[1792, 4080, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3849],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩, ⟨[4088, 7944, 8176, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 7944, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[8184, 3848, 8176, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[5896, 8176, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[4088, 7944, 8176, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 7944, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩, ⟨[8184, 3848, 8176, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[5896, 8176, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩]

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C22.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C22.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C22.admits mark listed))

#print axioms covered

end C22

namespace C23

def entries : List RouteWitness := [⟨[8184, 3848, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1008],0,[1008, 3848, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8184, 3848, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1520],0,[1008, 3848, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 0]⟩, ⟨[8184, 3848, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2544],0,[1008, 3848, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9, 0]⟩, ⟨[4088, 7944, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 768],1,[768, 4080, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 3849],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[4088, 7944, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1280],1,[768, 4080, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 3849],[2, 12, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11, 0]⟩, ⟨[4088, 7944, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2304],1,[768, 4080, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 3849],[2, 12, 1, 3, 4, 5, 6, 7, 8, 10, 11, 9, 0]⟩, ⟨[4088, 7944, 8176, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 512],9,[6136, 7944, 8176, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11]⟩, ⟨[8184, 3848, 8176, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 512],9,[5896, 8176, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11]⟩, ⟨[4088, 7944, 8176, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 7944, 8176, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[8184, 3848, 8176, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[5896, 8176, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[4088, 7944, 8176, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 7944, 8176, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩, ⟨[8184, 3848, 8176, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[5896, 8176, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩]

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C23.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C23.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C23.admits mark listed))

#print axioms covered

end C23

namespace C24

def entries : List RouteWitness := [⟨[8184, 3976, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2032],0,[2032, 3976, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8184, 3976, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3056],0,[2032, 3976, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩, ⟨[4088, 8072, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1920],1,[1920, 4080, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3977],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[4088, 8072, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2944],1,[1920, 4080, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3977],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩, ⟨[4088, 8072, 8176, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 8072, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[8184, 3976, 8176, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6024, 8176, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[4088, 8072, 8176, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 8072, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩, ⟨[8184, 3976, 8176, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6024, 8176, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩]

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C24.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C24.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C24.admits mark listed))

#print axioms covered

end C24

end ThirteenNoBeatLayout.OneBeatCore.AnchoredLinks
