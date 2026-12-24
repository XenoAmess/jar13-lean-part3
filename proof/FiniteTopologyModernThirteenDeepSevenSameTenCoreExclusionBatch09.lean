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

namespace TenCoreExcluded62

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 28, 572, 988, 4092]
def target : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 28, 572, 988]
def denseRows : Rows := [124, 124, 0, 0, 0, 0, 0, 124]
def embedding : Fin 8 → Fin 12 := ![0, 1, 2, 3, 4, 6, 7, 11]
def projection : Fin 12 → Fin 8 := ![0, 1, 2, 3, 4, 2, 5, 6, 2, 7, 7, 7]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  let dense : StrictOrder 8 denseRows := orderCheck_sound (by decide +kernel)
  exact no_firstCover_of_encodedDenseRetract core dense embedding projection
    (by decide +kernel) (by decide +kernel) (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded62

namespace TenCoreExcluded63

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 28, 636, 924, 4092]
def target : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 28, 636, 924]
def denseRows : Rows := [124, 124, 0, 0, 0, 0, 0, 124]
def embedding : Fin 8 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 10]
def projection : Fin 12 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 2, 2, 7, 7, 7]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  let dense : StrictOrder 8 denseRows := orderCheck_sound (by decide +kernel)
  exact no_firstCover_of_encodedDenseRetract core dense embedding projection
    (by decide +kernel) (by decide +kernel) (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded63

namespace TenCoreExcluded64

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 60, 636, 700, 3836]
def target : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 60, 636, 700]
def denseRows : Rows := [124, 124, 0, 0, 0, 0, 0, 124]
def embedding : Fin 8 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 10]
def projection : Fin 12 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 2, 2, 7, 7, 7]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  let dense : StrictOrder 8 denseRows := orderCheck_sound (by decide +kernel)
  exact no_firstCover_of_encodedDenseRetract core dense embedding projection
    (by decide +kernel) (by decide +kernel) (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded64

namespace TenCoreExcluded65

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 60, 636, 956, 4092]
def target : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 60, 636, 956]
def denseRows : Rows := [124, 124, 0, 0, 0, 0, 0, 124]
def embedding : Fin 8 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 10]
def projection : Fin 12 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 2, 2, 7, 7, 7]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  let dense : StrictOrder 8 denseRows := orderCheck_sound (by decide +kernel)
  exact no_firstCover_of_encodedDenseRetract core dense embedding projection
    (by decide +kernel) (by decide +kernel) (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded65

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
