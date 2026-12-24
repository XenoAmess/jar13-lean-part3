module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreTargetExclusionSupport

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open Topology DeepEightComparability

set_option maxRecDepth 40000
set_option maxHeartbeats 0

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

namespace TenCoreExcluded100

def rows : Rows := [6648, 6648, 4856, 0, 0, 0, 0, 0, 0, 4152, 6712, 4096, 0]
def target : Rows := [2552, 2552, 760, 0, 0, 0, 0, 0, 0, 56, 2616, 0]
def denseRows : Rows := [248, 248, 248, 0, 0, 0, 0, 0]
def embedding : Fin 8 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 7]
def projection : Fin 12 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 7, 3, 2, 2, 3]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  let dense : StrictOrder 8 denseRows := orderCheck_sound (by decide +kernel)
  exact no_firstCover_of_encodedDenseRetract core dense embedding projection
    (by decide +kernel) (by decide +kernel) (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded100

namespace TenCoreExcluded101

def rows : Rows := [6648, 6648, 4856, 0, 0, 0, 0, 0, 0, 4216, 6776, 4096, 0]
def target : Rows := [2552, 2552, 760, 0, 0, 0, 0, 0, 0, 120, 2680, 0]
def denseRows : Rows := [248, 248, 248, 0, 0, 0, 0, 0]
def embedding : Fin 8 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 7]
def projection : Fin 12 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 7, 3, 2, 2, 3]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  let dense : StrictOrder 8 denseRows := orderCheck_sound (by decide +kernel)
  exact no_firstCover_of_encodedDenseRetract core dense embedding projection
    (by decide +kernel) (by decide +kernel) (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded101

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
