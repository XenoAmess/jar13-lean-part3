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

namespace TenCoreExcluded51

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 52, 464, 4092]
def target : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 52, 464]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  exact no_firstCover_of_denseHeightOneCheck core (by decide +kernel)
    (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded51

namespace TenCoreExcluded52

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 112, 404, 4092]
def target : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 112, 404]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  exact no_firstCover_of_denseHeightOneCheck core (by decide +kernel)
    (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded52

namespace TenCoreExcluded54

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 540, 748, 3836]
def target : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 540, 748]
def denseRows : Rows := [124, 124, 0, 0, 0, 0, 0, 124]
def embedding : Fin 8 → Fin 12 := ![0, 1, 2, 3, 5, 6, 7, 11]
def projection : Fin 12 → Fin 8 := ![0, 1, 2, 3, 2, 4, 5, 6, 2, 7, 7, 7]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  let dense : StrictOrder 8 denseRows := orderCheck_sound (by decide +kernel)
  exact no_firstCover_of_encodedDenseRetract core dense embedding projection
    (by decide +kernel) (by decide +kernel) (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded54

namespace TenCoreExcluded55

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 540, 1004, 4092]
def target : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 540, 1004]
def denseRows : Rows := [124, 124, 0, 0, 0, 0, 0, 124]
def embedding : Fin 8 → Fin 12 := ![0, 1, 2, 3, 5, 6, 7, 11]
def projection : Fin 12 → Fin 8 := ![0, 1, 2, 3, 2, 4, 5, 6, 2, 7, 7, 7]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  let dense : StrictOrder 8 denseRows := orderCheck_sound (by decide +kernel)
  exact no_firstCover_of_encodedDenseRetract core dense embedding projection
    (by decide +kernel) (by decide +kernel) (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded55

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
