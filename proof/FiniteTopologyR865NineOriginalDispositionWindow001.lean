module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetDeletion000
public import FiniteTopologyR865NineOldTargetPilotChart0
public import FiniteTopologyR865NineOldTargetOther000
public import FiniteTopologyR865NineOldTargetOther001
public import FiniteTopologyR865NineOldTargetOther002

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_024 : OriginalNineDispositionAt 24 := by
  intro r found
  have fixed : originalNineRows[24]? = some [56, 448, 504, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_025 : OriginalNineDispositionAt 25 := by
  intro r found
  have fixed : originalNineRows[25]? = some [56, 456, 496, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_026 : OriginalNineDispositionAt 26 := by
  intro r found
  have fixed : originalNineRows[26]? = some [72, 496, 504, 0, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[0]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_027 : OriginalNineDispositionAt 27 := by
  intro r found
  have fixed : originalNineRows[27]? = some [72, 496, 504, 0, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[1]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_028 : OriginalNineDispositionAt 28 := by
  intro r found
  have fixed : originalNineRows[28]? = some [80, 384, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_029 : OriginalNineDispositionAt 29 := by
  intro r found
  have fixed : originalNineRows[29]? = some [80, 384, 480, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldPilotChart0.length := by decide +kernel
  let e := oldPilotChart0[0]'bound
  have included : e ∈ oldPilotChart0 := List.getElem_mem (l := oldPilotChart0) bound
  exact oldPilotChart0_first_cover order e.2 included

theorem fixedOriginalNineDisposition_030 : OriginalNineDispositionAt 30 := by
  intro r found
  have fixed : originalNineRows[30]? = some [80, 400, 480, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_031 : OriginalNineDispositionAt 31 := by
  intro r found
  have fixed : originalNineRows[31]? = some [80, 400, 480, 480, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther000.length := by decide +kernel
  let e := oldOther000[1]'bound
  have included : e ∈ oldOther000 := List.getElem_mem (l := oldOther000) bound
  exact oldOther000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_032 : OriginalNineDispositionAt 32 := by
  intro r found
  have fixed : originalNineRows[32]? = some [80, 416, 448, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_033 : OriginalNineDispositionAt 33 := by
  intro r found
  have fixed : originalNineRows[33]? = some [80, 416, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_034 : OriginalNineDispositionAt 34 := by
  intro r found
  have fixed : originalNineRows[34]? = some [80, 448, 432, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_035 : OriginalNineDispositionAt 35 := by
  intro r found
  have fixed : originalNineRows[35]? = some [80, 448, 432, 480, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther001.length := by decide +kernel
  let e := oldOther001[0]'bound
  have included : e ∈ oldOther001 := List.getElem_mem (l := oldOther001) bound
  exact oldOther001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_036 : OriginalNineDispositionAt 36 := by
  intro r found
  have fixed : originalNineRows[36]? = some [80, 448, 480, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther001.length := by decide +kernel
  let e := oldOther001[1]'bound
  have included : e ∈ oldOther001 := List.getElem_mem (l := oldOther001) bound
  exact oldOther001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_037 : OriginalNineDispositionAt 37 := by
  intro r found
  have fixed : originalNineRows[37]? = some [80, 464, 480, 480, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther002.length := by decide +kernel
  let e := oldOther002[0]'bound
  have included : e ∈ oldOther002 := List.getElem_mem (l := oldOther002) bound
  exact oldOther002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_038 : OriginalNineDispositionAt 38 := by
  intro r found
  have fixed : originalNineRows[38]? = some [96, 96, 384, 384, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_039 : OriginalNineDispositionAt 39 := by
  intro r found
  have fixed : originalNineRows[39]? = some [96, 96, 384, 384, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_040 : OriginalNineDispositionAt 40 := by
  intro r found
  have fixed : originalNineRows[40]? = some [96, 96, 384, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_041 : OriginalNineDispositionAt 41 := by
  intro r found
  have fixed : originalNineRows[41]? = some [96, 160, 288, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_042 : OriginalNineDispositionAt 42 := by
  intro r found
  have fixed : originalNineRows[42]? = some [96, 160, 320, 384, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_043 : OriginalNineDispositionAt 43 := by
  intro r found
  have fixed : originalNineRows[43]? = some [96, 160, 320, 384, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_044 : OriginalNineDispositionAt 44 := by
  intro r found
  have fixed : originalNineRows[44]? = some [96, 160, 320, 384, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_045 : OriginalNineDispositionAt 45 := by
  intro r found
  have fixed : originalNineRows[45]? = some [96, 160, 320, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_046 : OriginalNineDispositionAt 46 := by
  intro r found
  have fixed : originalNineRows[46]? = some [96, 192, 320, 384, 416, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_047 : OriginalNineDispositionAt 47 := by
  intro r found
  have fixed : originalNineRows[47]? = some [96, 272, 400, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem originalNineDispositions_window001 (i : Nat) (inside : i ∈ List.range' 24 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_024
  · exact fixedOriginalNineDisposition_025
  · exact fixedOriginalNineDisposition_026
  · exact fixedOriginalNineDisposition_027
  · exact fixedOriginalNineDisposition_028
  · exact fixedOriginalNineDisposition_029
  · exact fixedOriginalNineDisposition_030
  · exact fixedOriginalNineDisposition_031
  · exact fixedOriginalNineDisposition_032
  · exact fixedOriginalNineDisposition_033
  · exact fixedOriginalNineDisposition_034
  · exact fixedOriginalNineDisposition_035
  · exact fixedOriginalNineDisposition_036
  · exact fixedOriginalNineDisposition_037
  · exact fixedOriginalNineDisposition_038
  · exact fixedOriginalNineDisposition_039
  · exact fixedOriginalNineDisposition_040
  · exact fixedOriginalNineDisposition_041
  · exact fixedOriginalNineDisposition_042
  · exact fixedOriginalNineDisposition_043
  · exact fixedOriginalNineDisposition_044
  · exact fixedOriginalNineDisposition_045
  · exact fixedOriginalNineDisposition_046
  · exact fixedOriginalNineDisposition_047

#print axioms originalNineDispositions_window001

end FiniteTopology.R865SortedCorePrefix
