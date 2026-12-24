module

public import ThirteenTenCoreIntermediate10

@[expose] public section

namespace ThirteenTenCore.Intermediate.S10

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered07 : coversInBlock 672 96 = true := by decide +kernel

#print axioms covered07

end ThirteenTenCore.Intermediate.S10
