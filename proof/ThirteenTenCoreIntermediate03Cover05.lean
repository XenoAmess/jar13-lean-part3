module

public import ThirteenTenCoreIntermediate03

@[expose] public section

namespace ThirteenTenCore.Intermediate.S03

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem covered05 : coversInBlock 480 96 = true := by decide +kernel

#print axioms covered05

end ThirteenTenCore.Intermediate.S03
