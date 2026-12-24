module

public import ThirteenTenCoreIntermediate11

@[expose] public section

namespace ThirteenTenCore.Intermediate.S11

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered04 : coversInBlock 384 96 = true := by decide +kernel

#print axioms covered04

end ThirteenTenCore.Intermediate.S11
