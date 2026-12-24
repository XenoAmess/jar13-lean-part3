module

public import ThirteenElevenCoreIntermediate02

@[expose] public section

namespace ThirteenElevenCore.Intermediate.S02

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered04 : coversInBlock 384 96 = true := by decide +kernel

#print axioms covered04

end ThirteenElevenCore.Intermediate.S02
