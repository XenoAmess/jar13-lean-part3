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

namespace TenCoreExcluded18

def rows : Rows := [508, 252, 0, 0, 0, 0, 0, 0, 0, 0, 636, 896, 4092]
def target : Rows := [508, 252, 0, 0, 0, 0, 0, 0, 0, 0, 636, 896]
def cover : List CategoricalPiece := [⟨[0, 1, 2, 9, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 10, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 4, 5, 6, 7, 8, 9, 9, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 11, 11, 11], [7, 7, 7, 3, 4, 5, 6, 7, 8, 7, 7, 7], [0, 0, 0, 3, 4, 5, 6, 0, 8, 0, 0, 0]]⟩, ⟨[0, 1, 3, 8, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 2, 3, 4, 5, 6, 7, 8, 9, 3, 11], [0, 0, 2, 0, 4, 5, 6, 7, 8, 9, 0, 11], [8, 8, 2, 8, 4, 5, 6, 7, 8, 9, 8, 11], [11, 11, 2, 11, 4, 5, 6, 7, 11, 9, 11, 11], [7, 7, 2, 7, 4, 5, 6, 7, 7, 9, 7, 7], [0, 0, 2, 0, 4, 5, 6, 0, 0, 9, 0, 0]]⟩, ⟨[0, 1, 4, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 3, 10, 5, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 2, 5, 6, 7, 8, 9, 2, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 0, 11]]⟩, ⟨[0, 1, 5, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 3, 4, 10, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 2, 6, 7, 8, 9, 2, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 0, 11]]⟩, ⟨[0, 1, 6, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 3, 4, 5, 10, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 2, 7, 8, 9, 2, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 0, 11]]⟩, ⟨[0, 1, 7, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [11, 11, 2, 3, 4, 5, 6, 11, 8, 9, 10, 11], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 7], [0, 0, 2, 3, 4, 5, 6, 0, 8, 9, 10, 0]]⟩]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  exact profile.1.2 6 (by decide)
    (checkCategoricalPieces_sound core (pieces := cover) (by decide +kernel))

#print axioms excluded

end TenCoreExcluded18

namespace TenCoreExcluded19

def rows : Rows := [508, 252, 0, 0, 0, 0, 0, 0, 0, 0, 764, 768, 4092]
def target : Rows := [508, 252, 0, 0, 0, 0, 0, 0, 0, 0, 764, 768]
def cover : List CategoricalPiece := [⟨[0, 1, 2, 9, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 10, 3, 4, 5, 6, 7, 8, 9, 10, 11], [9, 9, 9, 3, 4, 5, 6, 7, 8, 9, 9, 11], [11, 11, 11, 3, 4, 5, 6, 7, 8, 11, 11, 11], [8, 8, 8, 3, 4, 5, 6, 7, 8, 8, 8, 8], [0, 0, 0, 3, 4, 5, 6, 7, 0, 0, 0, 0]]⟩, ⟨[0, 1, 3, 8, 10, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 2, 3, 4, 5, 6, 7, 8, 9, 3, 11], [0, 0, 2, 0, 4, 5, 6, 7, 8, 9, 0, 11], [8, 8, 2, 8, 4, 5, 6, 7, 8, 9, 8, 11], [11, 11, 2, 11, 4, 5, 6, 7, 11, 9, 11, 11], [8, 8, 2, 8, 4, 5, 6, 7, 8, 9, 8, 8], [0, 0, 2, 0, 4, 5, 6, 7, 0, 9, 0, 0]]⟩, ⟨[0, 1, 4, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 3, 10, 5, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 2, 5, 6, 7, 8, 9, 2, 11], [0, 0, 0, 3, 0, 5, 6, 7, 8, 9, 0, 11]]⟩, ⟨[0, 1, 5, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 3, 4, 10, 6, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 2, 6, 7, 8, 9, 2, 11], [0, 0, 0, 3, 4, 0, 6, 7, 8, 9, 0, 11]]⟩, ⟨[0, 1, 6, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 3, 4, 5, 10, 7, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 2, 7, 8, 9, 2, 11], [0, 0, 0, 3, 4, 5, 0, 7, 8, 9, 0, 11]]⟩, ⟨[0, 1, 7, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [7, 7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [10, 10, 2, 3, 4, 5, 6, 10, 8, 9, 10, 11], [2, 2, 2, 3, 4, 5, 6, 2, 8, 9, 2, 11], [0, 0, 0, 3, 4, 5, 6, 0, 8, 9, 0, 11]]⟩]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  exact profile.1.2 6 (by decide)
    (checkCategoricalPieces_sound core (pieces := cover) (by decide +kernel))

#print axioms excluded

end TenCoreExcluded19

namespace TenCoreExcluded22

def rows : Rows := [508, 252, 0, 0, 0, 0, 0, 0, 0, 260, 780, 1012, 4092]
def target : Rows := [508, 252, 0, 0, 0, 0, 0, 0, 0, 260, 780, 1012]
def denseRows : Rows := [124, 124, 0, 0, 0, 0, 0, 124]
def embedding : Fin 8 → Fin 12 := ![0, 1, 2, 4, 5, 6, 7, 11]
def projection : Fin 12 → Fin 8 := ![0, 1, 2, 2, 3, 4, 5, 6, 2, 2, 0, 7]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  let dense : StrictOrder 8 denseRows := orderCheck_sound (by decide +kernel)
  exact no_firstCover_of_encodedDenseRetract core dense embedding projection
    (by decide +kernel) (by decide +kernel) (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded22

namespace TenCoreExcluded23

def rows : Rows := [508, 252, 0, 0, 0, 0, 0, 0, 0, 260, 796, 996, 4092]
def target : Rows := [508, 252, 0, 0, 0, 0, 0, 0, 0, 260, 796, 996]
def denseRows : Rows := [252, 252, 0, 0, 0, 0, 0, 0, 28, 228]
def embedding : Fin 10 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 7, 10, 11]
def projection : Fin 12 → Fin 10 := ![0, 1, 2, 3, 4, 5, 6, 7, 2, 2, 8, 9]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  let dense : StrictOrder 10 denseRows := orderCheck_sound (by decide +kernel)
  exact no_firstCover_of_encodedDenseRetract core dense embedding projection
    (by decide +kernel) (by decide +kernel) (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded23

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
