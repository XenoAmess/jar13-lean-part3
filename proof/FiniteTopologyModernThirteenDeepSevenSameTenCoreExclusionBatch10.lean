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

namespace TenCoreExcluded66

def rows : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 124, 764, 892, 4092]
def target : Rows := [508, 508, 0, 0, 0, 0, 0, 0, 0, 124, 764, 892]
def denseRows : Rows := [124, 124, 0, 0, 0, 0, 0, 124]
def embedding : Fin 8 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 9]
def projection : Fin 12 → Fin 8 := ![0, 1, 2, 3, 4, 5, 6, 2, 2, 7, 7, 7]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 12 target := orderCheck_sound (by decide +kernel)
  have profile := survivor_profile_of_actual order core 12 (by decide +kernel) actual
  let dense : StrictOrder 8 denseRows := orderCheck_sound (by decide +kernel)
  exact no_firstCover_of_encodedDenseRetract core dense embedding projection
    (by decide +kernel) (by decide +kernel) (firstCover_of_depthOne (P := CategoryOrder core) profile)

#print axioms excluded

end TenCoreExcluded66

namespace TenCoreExcluded67

def rows : Rows := [508, 1660, 0, 0, 0, 0, 0, 0, 0, 1028, 0, 1528, 4092]
def target : Rows := [508, 636, 0, 0, 0, 0, 0, 0, 0, 0, 1016]
def cover : List CategoricalPiece := [⟨[0, 1, 2, 8, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 0, 0, 3, 4, 5, 6, 7, 8, 9, 10], [8, 8, 8, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 10, 3, 4, 5, 6, 7, 10, 9, 10], [3, 3, 3, 3, 4, 5, 6, 7, 3, 9, 3], [0, 0, 0, 0, 4, 5, 6, 7, 0, 9, 0]]⟩, ⟨[0, 1, 3, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 2, 10, 4, 5, 6, 7, 8, 9, 10], [3, 3, 2, 3, 4, 5, 6, 7, 8, 9, 3], [0, 0, 2, 0, 4, 5, 6, 7, 8, 9, 0]]⟩, ⟨[0, 1, 4, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [4, 4, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 2, 3, 10, 5, 6, 7, 8, 9, 10], [3, 3, 2, 3, 3, 5, 6, 7, 8, 9, 3], [0, 0, 2, 0, 0, 5, 6, 7, 8, 9, 0]]⟩, ⟨[0, 1, 5, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [5, 5, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 2, 3, 4, 10, 6, 7, 8, 9, 10], [3, 3, 2, 3, 4, 3, 6, 7, 8, 9, 3], [0, 0, 2, 0, 4, 0, 6, 7, 8, 9, 0]]⟩, ⟨[0, 1, 6, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 10, 2, 3, 4, 5, 10, 7, 8, 9, 10], [3, 3, 2, 3, 4, 5, 3, 7, 8, 9, 3], [0, 0, 2, 0, 4, 5, 0, 7, 8, 9, 0]]⟩, ⟨[0, 1, 7, 9, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [7, 9, 2, 3, 4, 5, 6, 7, 8, 9, 10], [10, 9, 2, 3, 4, 5, 6, 10, 8, 9, 10], [10, 10, 2, 3, 4, 5, 6, 10, 8, 10, 10], [3, 3, 2, 3, 4, 5, 6, 3, 8, 3, 3], [0, 0, 2, 0, 4, 5, 6, 0, 8, 0, 0]]⟩]
def immediatelyAfter : Rows := [508, 1660, 0, 0, 0, 0, 0, 0, 0, 1028, 0, 1528]

theorem excluded (order : StrictOrder 13 rows) : ¬ HasAtlasProfile (ofRows order 12) 7 2 7 1 := by
  intro actual
  let core : StrictOrder 11 target := orderCheck_sound (by decide +kernel)
  let after : StrictOrder 12 immediatelyAfter := orderCheck_sound (by decide +kernel)
  have full := survivor_profile_of_actual order after 12 (by decide +kernel) actual
  have profile := profile_descends_checked_beat after core 9 1
    (by decide +kernel) (by decide +kernel) full
  exact profile.1.2 6 (by decide)
    (checkCategoricalPieces_sound core (pieces := cover) (by decide +kernel))

#print axioms excluded

end TenCoreExcluded67

namespace TenCoreExcluded68

def rows : Rows := [508, 1788, 0, 0, 0, 0, 0, 0, 0, 1028, 0, 1528, 4092]
def target : Rows := [508, 764, 0, 0, 0, 0, 0, 0, 0, 0, 1016]
def immediatelyAfter : Rows := [508, 1788, 0, 0, 0, 0, 0, 0, 0, 1028, 0, 1528]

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

end TenCoreExcluded68

namespace TenCoreExcluded70

def rows : Rows := [508, 2044, 0, 0, 0, 0, 0, 0, 0, 1028, 0, 1272, 3836]
def target : Rows := [508, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 760]
def immediatelyAfter : Rows := [508, 2044, 0, 0, 0, 0, 0, 0, 0, 1028, 0, 1272]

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

end TenCoreExcluded70

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
