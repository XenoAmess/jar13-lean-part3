module

public import FiniteTopologyR865OriginalTwoBeatRowsCheck
public import FiniteTopologyR865OriginalTwoBeatRawFloor7
public import FiniteTopologyR865OriginalTwoBeatSource7BankTransport
public import FiniteTopologyR490ArchivedFloorChecks
public import FiniteTopologyLSWeakDeletionLevelLayouts

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open R490FloorChecks WeakDeletionLevelLayouts WeakDeletionAddSixTwoBeatSmall
open WeakDeletionAddSixTwoBeatRawFloor7

def originalExtraMaxima7 : List (Rows × List (List (Fin 11))) := [
  ⟨[248, 1816, 2016, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩,
  ⟨[120, 1944, 2016, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩,
  ⟨[1144, 1944, 2016, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩,
  ⟨[1656, 1944, 2016, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩,
  ⟨[120, 1928, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 4], [5, 7], [6], [8], [9], [10]]⟩,
  ⟨[1144, 1928, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 4], [5, 7], [6], [8], [9], [10]]⟩,
  ⟨[56, 1992, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 4], [5, 6], [7], [8], [9], [10]]⟩,
  ⟨[1080, 1992, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 4], [5, 6], [7], [8], [9], [10]]⟩,
  ⟨[1592, 1992, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 4], [5, 6], [7], [8], [9], [10]]⟩,
  ⟨[1848, 1992, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 4], [5, 6], [7], [8], [9], [10]]⟩,
  ⟨[24, 2024, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩,
  ⟨[1048, 2024, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩,
  ⟨[1560, 2024, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩,
  ⟨[1816, 2024, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩,
  ⟨[1944, 2024, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩,
  ⟨[120, 1920, 2040, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 7], [4, 8], [5], [6], [9], [10]]⟩,
  ⟨[56, 1984, 2040, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 6], [4, 7], [5], [8], [9], [10]]⟩,
  ⟨[1080, 1984, 2040, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 6], [4, 7], [5], [8], [9], [10]]⟩,
  ⟨[1592, 1984, 2040, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 6], [4, 7], [5], [8], [9], [10]]⟩,
  ⟨[24, 2016, 2040, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩,
  ⟨[1048, 2016, 2040, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩,
  ⟨[1560, 2016, 2040, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩,
  ⟨[1816, 2016, 2040, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩,
  ⟨[1944, 2016, 2040, 0, 0, 0, 0, 0, 0, 0, 0], [[3, 5], [4, 6], [7], [8], [9], [10]]⟩
]

def originalExtraMaxima7Check (r : Rows) : Bool :=
  originalExtraMaxima7.any (fun entry => entry.1 == r)

def originalLayoutCheck227 (r : Rows) : Bool :=
  coreRejected 11 2 7 7 r || originalSmallSourceRows7.contains r ||
    originalExtraMaxima7Check r || twoBeatRowsCheck 11 3 encodedTargetRows r

def original227OrderedRows : List Rows :=
  [rowsFromLower 11 [0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3],
   rowsFromLower 11 [0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 15],
   rowsFromLower 11 [0, 0, 3, 3, 3, 3, 3, 3, 3, 15, 15],
   rowsFromLower 11 [0, 0, 3, 3, 3, 3, 3, 3, 15, 15, 15],
   rowsFromLower 11 [0, 0, 3, 3, 3, 3, 3, 15, 15, 15, 15],
   rowsFromLower 11 [0, 0, 3, 3, 3, 3, 15, 15, 15, 15, 15],
   rowsFromLower 11 [0, 0, 3, 3, 3, 15, 15, 15, 15, 15, 15],
   rowsFromLower 11 [0, 0, 3, 3, 15, 15, 15, 15, 15, 15, 15]]

theorem original227_layouts_eq : layouts 2 2 7 = original227OrderedRows := by
  decide +kernel

#print axioms original227_layouts_eq

end FiniteTopology.WeakDeletionAddSixTwoBeat
