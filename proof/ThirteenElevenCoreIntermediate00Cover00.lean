module

public import ThirteenElevenCoreIntermediate00

@[expose] public section

namespace ThirteenElevenCore.Intermediate.S00

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered00 : coversInBlock 0 96 = true := by decide +kernel

#print axioms covered00

end ThirteenElevenCore.Intermediate.S00
