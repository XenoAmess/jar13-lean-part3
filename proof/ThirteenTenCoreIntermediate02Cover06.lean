module

public import ThirteenTenCoreIntermediate02

@[expose] public section

namespace ThirteenTenCore.Intermediate.S02

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered06 : coversInBlock 576 52 = true := by decide +kernel

#print axioms covered06

end ThirteenTenCore.Intermediate.S02
