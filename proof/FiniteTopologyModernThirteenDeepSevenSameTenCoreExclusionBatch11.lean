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

namespace TenCoreExcluded71

def rows : Rows := [508, 2044, 0, 0, 0, 0, 0, 0, 0, 1028, 0, 1528, 4092]
def target : Rows := [508, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 1016]
def immediatelyAfter : Rows := [508, 2044, 0, 0, 0, 0, 0, 0, 0, 1028, 0, 1528]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 11 target := orderCheck_sound (by decide +kernel)
  let after : StrictOrder 12 immediatelyAfter := orderCheck_sound (by decide +kernel)
  have full := survivor_profile_of_actual order after 12 (by decide +kernel) actual
  have profile := profile_descends_checked_beat after core 9 1
    (by decide +kernel) (by decide +kernel) full
  exact no_firstCover_of_denseHeightOneCheck core (by decide +kernel)
    (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded71

namespace TenCoreExcluded73

def rows : Rows := [2044, 252, 0, 0, 0, 0, 0, 0, 0, 1028, 0, 1528, 4092]
def target : Rows := [1020, 252, 0, 0, 0, 0, 0, 0, 0, 0, 1016]
def immediatelyAfter : Rows := [2044, 252, 0, 0, 0, 0, 0, 0, 0, 1028, 0, 1528]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 11 target := orderCheck_sound (by decide +kernel)
  let after : StrictOrder 12 immediatelyAfter := orderCheck_sound (by decide +kernel)
  have full := survivor_profile_of_actual order after 12 (by decide +kernel) actual
  have profile := profile_descends_checked_beat after core 9 0
    (by decide +kernel) (by decide +kernel) full
  exact no_firstCover_of_denseHeightOneCheck core (by decide +kernel)
    (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded73

namespace TenCoreExcluded75

def rows : Rows := [5112, 5112, 6392, 0, 0, 0, 0, 0, 0, 4096, 6656, 4096, 0]
def target : Rows := [1016, 1016, 2296, 0, 0, 0, 0, 0, 0, 0, 2560, 0]
def denseRows : Rows := [248, 248, 248, 0, 0, 0, 0, 0]
def embedding : Fin 8 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 7]
def projection : Fin 12 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 7, 3, 3, 2, 2]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  let dense : StrictOrder 8 denseRows := orderCheck_sound (by decide +kernel)
  exact no_firstCover_of_encodedDenseRetract core dense embedding projection
    (by decide +kernel) (by decide +kernel) (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded75

namespace TenCoreExcluded76

def rows : Rows := [5112, 5112, 6648, 0, 0, 0, 0, 0, 0, 4096, 6656, 4096, 0]
def target : Rows := [1016, 1016, 2552, 0, 0, 0, 0, 0, 0, 0, 2560, 0]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  exact no_firstCover_of_denseHeightOneCheck core (by decide +kernel)
    (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded76

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
