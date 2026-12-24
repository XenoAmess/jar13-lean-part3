module

public import ThirteenOneBeatCoreScreen

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.Screen.S17

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def written : List CoreScreen := [
  ⟨[4088, 4040, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[24, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[2072, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[3096, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[3608, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[3864, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[3992, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[4056, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[4088, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[8, 4088, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[2056, 4088, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[3080, 4088, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[3592, 4088, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[3848, 4088, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[3976, 4088, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[4040, 4088, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[4072, 4088, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[4088, 4088, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[4092, 4092, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[4092, 4092, 2048, 2048, 0, 0, 0, 0, 0, 0, 0, 0], false, 0, 0⟩,
  ⟨[4092, 4092, 3072, 3072, 0, 0, 0, 0, 0, 0, 0, 0], true, 0, 0⟩,
  ⟨[4092, 4092, 3584, 3584, 0, 0, 0, 0, 0, 0, 0, 0], true, 0, 0⟩,
  ⟨[4092, 4092, 3840, 3840, 0, 0, 0, 0, 0, 0, 0, 0], true, 0, 0⟩,
  ⟨[4092, 4092, 3968, 3968, 0, 0, 0, 0, 0, 0, 0, 0], true, 0, 0⟩,
  ⟨[4092, 4092, 4032, 4032, 0, 0, 0, 0, 0, 0, 0, 0], true, 0, 0⟩,
  ⟨[4092, 4092, 4064, 4064, 0, 0, 0, 0, 0, 0, 0, 0], true, 0, 0⟩,
  ⟨[4092, 4092, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 0], true, 0, 0⟩
]

theorem rows_agree : written.map CoreScreen.core = ((Normalized.validLayouts 8).drop 1632).take 27 :=
  by decide +kernel

theorem verified : written.all CoreScreen.verifies = true := by decide +kernel

#print axioms rows_agree
#print axioms verified

end ThirteenNoBeatLayout.OneBeatCore.Screen.S17
