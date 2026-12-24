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

namespace TenCoreExcluded31

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 0, 516, 1016, 4092]
def target : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 0, 516, 1016]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  exact no_firstCover_of_denseHeightOneCheck core (by decide +kernel)
    (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded31

namespace TenCoreExcluded34

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 0, 524, 1008, 4092]
def target : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 0, 524, 1008]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  exact no_firstCover_of_denseHeightOneCheck core (by decide +kernel)
    (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded34

namespace TenCoreExcluded36

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 0, 540, 992, 4092]
def target : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 0, 540, 992]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  exact no_firstCover_of_denseHeightOneCheck core (by decide +kernel)
    (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded36

namespace TenCoreExcluded41

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 20, 484, 4092]
def target : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 12, 20, 484]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  exact no_firstCover_of_denseHeightOneCheck core (by decide +kernel)
    (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded41

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
