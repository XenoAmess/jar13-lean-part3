module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOriginalTargetDispositionsPilot
public import FiniteTopologyR865OriginalNineTargetSmallFixedCovers

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_001 : OriginalNineDispositionAt 1 := by
  intro r found
  have fixed : originalNineRows[1]? = some [24, 480, 504, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  exact R865NineTargetPilot.original_ordinary_first_cover order

theorem fixedOriginalNineDisposition_002 : OriginalNineDispositionAt 2 := by
  intro r found
  have fixed : originalNineRows[2]? = some [24, 488, 496, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_003 : OriginalNineDispositionAt 3 := by
  intro r found
  have fixed : originalNineRows[3]? = some [24, 488, 496, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  exact R865NineTargetPilot.original_deletion_first_cover order

theorem fixedOriginalNineDisposition_004 : OriginalNineDispositionAt 4 := by
  intro r found
  have fixed : originalNineRows[4]? = some [48, 80, 384, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_005 : OriginalNineDispositionAt 5 := by
  intro r found
  have fixed : originalNineRows[5]? = some [48, 80, 416, 448, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_006 : OriginalNineDispositionAt 6 := by
  intro r found
  have fixed : originalNineRows[6]? = some [48, 192, 304, 448, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_007 : OriginalNineDispositionAt 7 := by
  intro r found
  have fixed : originalNineRows[7]? = some [48, 192, 336, 416, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_008 : OriginalNineDispositionAt 8 := by
  intro r found
  have fixed : originalNineRows[8]? = some [48, 272, 448, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_009 : OriginalNineDispositionAt 9 := by
  intro r found
  have fixed : originalNineRows[9]? = some [48, 304, 448, 448, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_010 : OriginalNineDispositionAt 10 := by
  intro r found
  have fixed : originalNineRows[10]? = some [48, 320, 384, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_011 : OriginalNineDispositionAt 11 := by
  intro r found
  have fixed : originalNineRows[11]? = some [48, 320, 400, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_012 : OriginalNineDispositionAt 12 := by
  intro r found
  have fixed : originalNineRows[12]? = some [48, 336, 416, 448, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_013 : OriginalNineDispositionAt 13 := by
  intro r found
  have fixed : originalNineRows[13]? = some [48, 384, 448, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_014 : OriginalNineDispositionAt 14 := by
  intro r found
  have fixed : originalNineRows[14]? = some [48, 384, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_016 : OriginalNineDispositionAt 16 := by
  intro r found
  have fixed : originalNineRows[16]? = some [48, 400, 448, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_017 : OriginalNineDispositionAt 17 := by
  intro r found
  have fixed : originalNineRows[17]? = some [48, 448, 448, 432, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_018 : OriginalNineDispositionAt 18 := by
  intro r found
  have fixed : originalNineRows[18]? = some [48, 448, 448, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_019 : OriginalNineDispositionAt 19 := by
  intro r found
  have fixed : originalNineRows[19]? = some [48, 448, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_020 : OriginalNineDispositionAt 20 := by
  intro r found
  have fixed : originalNineRows[20]? = some [48, 448, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_021 : OriginalNineDispositionAt 21 := by
  intro r found
  have fixed : originalNineRows[21]? = some [48, 448, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_022 : OriginalNineDispositionAt 22 := by
  intro r found
  have fixed : originalNineRows[22]? = some [48, 464, 480, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_023 : OriginalNineDispositionAt 23 := by
  intro r found
  have fixed : originalNineRows[23]? = some [48, 464, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem originalNineDispositions_window000 (i : Nat) (inside : i ∈ List.range' 0 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_000
  · exact fixedOriginalNineDisposition_001
  · exact fixedOriginalNineDisposition_002
  · exact fixedOriginalNineDisposition_003
  · exact fixedOriginalNineDisposition_004
  · exact fixedOriginalNineDisposition_005
  · exact fixedOriginalNineDisposition_006
  · exact fixedOriginalNineDisposition_007
  · exact fixedOriginalNineDisposition_008
  · exact fixedOriginalNineDisposition_009
  · exact fixedOriginalNineDisposition_010
  · exact fixedOriginalNineDisposition_011
  · exact fixedOriginalNineDisposition_012
  · exact fixedOriginalNineDisposition_013
  · exact fixedOriginalNineDisposition_014
  · exact fixedOriginalNineDisposition_015
  · exact fixedOriginalNineDisposition_016
  · exact fixedOriginalNineDisposition_017
  · exact fixedOriginalNineDisposition_018
  · exact fixedOriginalNineDisposition_019
  · exact fixedOriginalNineDisposition_020
  · exact fixedOriginalNineDisposition_021
  · exact fixedOriginalNineDisposition_022
  · exact fixedOriginalNineDisposition_023

#print axioms originalNineDispositions_window000

end FiniteTopology.R865SortedCorePrefix
