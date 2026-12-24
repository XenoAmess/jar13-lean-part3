module

public import ThirteenTenCoreIntermediate07

@[expose] public section

namespace ThirteenTenCore.Intermediate.S07

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered07 : coversInBlock 672 28 = true := by decide +kernel

#print axioms covered07

end ThirteenTenCore.Intermediate.S07
