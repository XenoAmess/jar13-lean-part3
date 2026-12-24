module

public import ThirteenTenCoreIntermediate04

@[expose] public section

namespace ThirteenTenCore.Intermediate.S04

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered00 : coversInBlock 0 96 = true := by decide +kernel

#print axioms covered00

end ThirteenTenCore.Intermediate.S04
