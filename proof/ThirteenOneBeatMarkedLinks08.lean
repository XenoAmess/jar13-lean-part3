module

public import ThirteenOneBeatOutcomeSupport
public import ThirteenOneBeatAnchoredShard25
public import ThirteenOneBeatAnchoredShard26
public import ThirteenOneBeatAnchoredShard27

public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.AnchoredLinks

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace C25

def entries : List RouteWitness := [⟨[8184, 3976, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1008],0,[1008, 3976, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8184, 3976, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1520],0,[1008, 3976, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 0]⟩, ⟨[8184, 3976, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2544],0,[1008, 3976, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 9, 0]⟩, ⟨[4088, 8072, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 896],1,[896, 4080, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 3977],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[4088, 8072, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1408],1,[896, 4080, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 3977],[2, 12, 1, 3, 4, 5, 6, 7, 8, 10, 9, 11, 0]⟩, ⟨[4088, 8072, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2432],1,[896, 4080, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 3977],[2, 12, 1, 3, 4, 5, 6, 7, 8, 10, 11, 9, 0]⟩, ⟨[4088, 8072, 8176, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 512],9,[6136, 8072, 8176, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11]⟩, ⟨[8184, 3976, 8176, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 512],9,[6024, 8176, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11]⟩, ⟨[4088, 8072, 8176, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 8072, 8176, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[8184, 3976, 8176, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6024, 8176, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[4088, 8072, 8176, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 8072, 8176, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩, ⟨[8184, 3976, 8176, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6024, 8176, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩]

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C25.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C25.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C25.admits mark listed))

#print axioms covered

end C25

namespace C26

def entries : List RouteWitness := [⟨[8184, 3976, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 496],0,[496, 3976, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8184, 3976, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 752],0,[496, 3976, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 0]⟩, ⟨[8184, 3976, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 1264],0,[496, 3976, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11, 0]⟩, ⟨[8184, 3976, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 2288],0,[496, 3976, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 8, 0]⟩, ⟨[4088, 8072, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 384],1,[384, 4080, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 3977],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[4088, 8072, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 640],1,[384, 4080, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 3977],[2, 12, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11, 0]⟩, ⟨[4088, 8072, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 1152],1,[384, 4080, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 3977],[2, 12, 1, 3, 4, 5, 6, 7, 9, 10, 8, 11, 0]⟩, ⟨[4088, 8072, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 2176],1,[384, 4080, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 3977],[2, 12, 1, 3, 4, 5, 6, 7, 9, 10, 11, 8, 0]⟩, ⟨[4088, 8072, 8176, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 256],8,[6136, 8072, 8176, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 12, 8, 9, 10, 11]⟩, ⟨[8184, 3976, 8176, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 256],8,[6024, 8176, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 12, 8, 9, 10, 11]⟩, ⟨[4088, 8072, 8176, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 512],9,[6136, 8072, 8176, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11]⟩, ⟨[8184, 3976, 8176, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 512],9,[6024, 8176, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 12, 9, 10, 11]⟩, ⟨[4088, 8072, 8176, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 8072, 8176, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[8184, 3976, 8176, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6024, 8176, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[4088, 8072, 8176, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 8072, 8176, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩, ⟨[8184, 3976, 8176, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6024, 8176, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩]

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C26.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C26.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C26.admits mark listed))

#print axioms covered

end C26

namespace C27

def entries : List RouteWitness := [⟨[8184, 4040, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2032],0,[2032, 4040, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[8184, 4040, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3056],0,[2032, 4040, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],[12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩, ⟨[4088, 8136, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1984],1,[1984, 4080, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4041],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0]⟩, ⟨[4088, 8136, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 3008],1,[1984, 4080, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4041],[2, 12, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10, 0]⟩, ⟨[4088, 8136, 8176, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6136, 8136, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[8184, 4040, 8176, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 1024],10,[6088, 8176, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 12, 10, 11]⟩, ⟨[4088, 8136, 8176, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6136, 8136, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩, ⟨[8184, 4040, 8176, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 2048],11,[6088, 8176, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩]

theorem checked : entries.all RouteWitness.verified = true := by decide +kernel
theorem has_disposition : entries.all (fun entry => ruledModels.contains entry.model) = true := by decide +kernel

theorem written_covered (mark : Fin 12) :
    (AnchoredChecks.C27.observed mark).all (fun row => (entries.map RouteWitness.key).contains (mark,row)) = true := by
  fin_cases mark <;> decide +kernel

theorem covered {mark : Fin 12} {raw : Rows}
    (listed : raw ∈ scannedMarkedRows AnchoredChecks.C27.core mark) : RouteBankOutcome mark raw :=
  outcome_of_link checked has_disposition (observed_entry_has_route (written_covered mark) (AnchoredChecks.C27.admits mark listed))

#print axioms covered

end C27

end ThirteenNoBeatLayout.OneBeatCore.AnchoredLinks
