module

public import ThirteenElevenCoreIntermediate00

@[expose] public section

namespace ThirteenElevenCore.Intermediate.S00

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered02 : coversInBlock 192 96 = true := by decide +kernel

#print axioms covered02

end ThirteenElevenCore.Intermediate.S00
