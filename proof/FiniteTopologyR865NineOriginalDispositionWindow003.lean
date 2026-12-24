module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther003
public import FiniteTopologyR865NineOldTargetOther004
public import FiniteTopologyR865NineOldTargetOther005
public import FiniteTopologyR865NineOldTargetOther006
public import FiniteTopologyR865NineOldTargetOther007
public import FiniteTopologyR865NineOldTargetOther008

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_072 : OriginalNineDispositionAt 72 := by
  intro r found
  have fixed : originalNineRows[72]? = some [96, 416, 448, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_073 : OriginalNineDispositionAt 73 := by
  intro r found
  have fixed : originalNineRows[73]? = some [96, 416, 448, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_074 : OriginalNineDispositionAt 74 := by
  intro r found
  have fixed : originalNineRows[74]? = some [96, 416, 464, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_075 : OriginalNineDispositionAt 75 := by
  intro r found
  have fixed : originalNineRows[75]? = some [96, 416, 464, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther003.length := by decide +kernel
  let e := oldOther003[1]'bound
  have included : e ∈ oldOther003 := List.getElem_mem (l := oldOther003) bound
  exact oldOther003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_076 : OriginalNineDispositionAt 76 := by
  intro r found
  have fixed : originalNineRows[76]? = some [96, 416, 496, 496, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther004.length := by decide +kernel
  let e := oldOther004[0]'bound
  have included : e ∈ oldOther004 := List.getElem_mem (l := oldOther004) bound
  exact oldOther004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_077 : OriginalNineDispositionAt 77 := by
  intro r found
  have fixed : originalNineRows[77]? = some [96, 432, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_078 : OriginalNineDispositionAt 78 := by
  intro r found
  have fixed : originalNineRows[78]? = some [96, 432, 464, 480, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther004.length := by decide +kernel
  let e := oldOther004[1]'bound
  have included : e ∈ oldOther004 := List.getElem_mem (l := oldOther004) bound
  exact oldOther004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_079 : OriginalNineDispositionAt 79 := by
  intro r found
  have fixed : originalNineRows[79]? = some [96, 448, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther005.length := by decide +kernel
  let e := oldOther005[0]'bound
  have included : e ∈ oldOther005 := List.getElem_mem (l := oldOther005) bound
  exact oldOther005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_080 : OriginalNineDispositionAt 80 := by
  intro r found
  have fixed : originalNineRows[80]? = some [96, 464, 480, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther005.length := by decide +kernel
  let e := oldOther005[1]'bound
  have included : e ∈ oldOther005 := List.getElem_mem (l := oldOther005) bound
  exact oldOther005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_081 : OriginalNineDispositionAt 81 := by
  intro r found
  have fixed : originalNineRows[81]? = some [96, 480, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther006.length := by decide +kernel
  let e := oldOther006[0]'bound
  have included : e ∈ oldOther006 := List.getElem_mem (l := oldOther006) bound
  exact oldOther006_first_cover order e.2 included

theorem fixedOriginalNineDisposition_082 : OriginalNineDispositionAt 82 := by
  intro r found
  have fixed : originalNineRows[82]? = some [96, 504, 504, 384, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther006.length := by decide +kernel
  let e := oldOther006[1]'bound
  have included : e ∈ oldOther006 := List.getElem_mem (l := oldOther006) bound
  exact oldOther006_first_cover order e.2 included

theorem fixedOriginalNineDisposition_083 : OriginalNineDispositionAt 83 := by
  intro r found
  have fixed : originalNineRows[83]? = some [96, 504, 504, 384, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther007.length := by decide +kernel
  let e := oldOther007[0]'bound
  have included : e ∈ oldOther007 := List.getElem_mem (l := oldOther007) bound
  exact oldOther007_first_cover order e.2 included

theorem fixedOriginalNineDisposition_084 : OriginalNineDispositionAt 84 := by
  intro r found
  have fixed : originalNineRows[84]? = some [96, 504, 504, 384, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther007.length := by decide +kernel
  let e := oldOther007[1]'bound
  have included : e ∈ oldOther007 := List.getElem_mem (l := oldOther007) bound
  exact oldOther007_first_cover order e.2 included

theorem fixedOriginalNineDisposition_085 : OriginalNineDispositionAt 85 := by
  intro r found
  have fixed : originalNineRows[85]? = some [96, 504, 504, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther008.length := by decide +kernel
  let e := oldOther008[0]'bound
  have included : e ∈ oldOther008 := List.getElem_mem (l := oldOther008) bound
  exact oldOther008_first_cover order e.2 included

theorem fixedOriginalNineDisposition_086 : OriginalNineDispositionAt 86 := by
  intro r found
  have fixed : originalNineRows[86]? = some [112, 400, 416, 448, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_087 : OriginalNineDispositionAt 87 := by
  intro r found
  have fixed : originalNineRows[87]? = some [112, 400, 448, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_088 : OriginalNineDispositionAt 88 := by
  intro r found
  have fixed : originalNineRows[88]? = some [112, 400, 480, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_089 : OriginalNineDispositionAt 89 := by
  intro r found
  have fixed : originalNineRows[89]? = some [112, 400, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_090 : OriginalNineDispositionAt 90 := by
  intro r found
  have fixed : originalNineRows[90]? = some [112, 416, 448, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_091 : OriginalNineDispositionAt 91 := by
  intro r found
  have fixed : originalNineRows[91]? = some [112, 416, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_092 : OriginalNineDispositionAt 92 := by
  intro r found
  have fixed : originalNineRows[92]? = some [112, 432, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_093 : OriginalNineDispositionAt 93 := by
  intro r found
  have fixed : originalNineRows[93]? = some [112, 448, 448, 432, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_094 : OriginalNineDispositionAt 94 := by
  intro r found
  have fixed : originalNineRows[94]? = some [120, 408, 480, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_095 : OriginalNineDispositionAt 95 := by
  intro r found
  have fixed : originalNineRows[95]? = some [144, 272, 480, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem originalNineDispositions_window003 (i : Nat) (inside : i ∈ List.range' 72 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_072
  · exact fixedOriginalNineDisposition_073
  · exact fixedOriginalNineDisposition_074
  · exact fixedOriginalNineDisposition_075
  · exact fixedOriginalNineDisposition_076
  · exact fixedOriginalNineDisposition_077
  · exact fixedOriginalNineDisposition_078
  · exact fixedOriginalNineDisposition_079
  · exact fixedOriginalNineDisposition_080
  · exact fixedOriginalNineDisposition_081
  · exact fixedOriginalNineDisposition_082
  · exact fixedOriginalNineDisposition_083
  · exact fixedOriginalNineDisposition_084
  · exact fixedOriginalNineDisposition_085
  · exact fixedOriginalNineDisposition_086
  · exact fixedOriginalNineDisposition_087
  · exact fixedOriginalNineDisposition_088
  · exact fixedOriginalNineDisposition_089
  · exact fixedOriginalNineDisposition_090
  · exact fixedOriginalNineDisposition_091
  · exact fixedOriginalNineDisposition_092
  · exact fixedOriginalNineDisposition_093
  · exact fixedOriginalNineDisposition_094
  · exact fixedOriginalNineDisposition_095

#print axioms originalNineDispositions_window003

end FiniteTopology.R865SortedCorePrefix
