module

public import ThirteenElevenCoreIntermediate00

@[expose] public section

namespace ThirteenElevenCore.Intermediate.S00

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered05 : coversInBlock 480 87 = true := by decide +kernel

#print axioms covered05

end ThirteenElevenCore.Intermediate.S00
