module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther008
public import FiniteTopologyR865NineOldTargetDeletion000
public import FiniteTopologyR865NineOldTargetOther009
public import FiniteTopologyR865NineOldTargetOther010

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_096 : OriginalNineDispositionAt 96 := by
  intro r found
  have fixed : originalNineRows[96]? = some [144, 272, 480, 480, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther008.length := by decide +kernel
  let e := oldOther008[1]'bound
  have included : e ∈ oldOther008 := List.getElem_mem (l := oldOther008) bound
  exact oldOther008_first_cover order e.2 included

theorem fixedOriginalNineDisposition_097 : OriginalNineDispositionAt 97 := by
  intro r found
  have fixed : originalNineRows[97]? = some [144, 272, 480, 480, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 2 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[2]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_098 : OriginalNineDispositionAt 98 := by
  intro r found
  have fixed : originalNineRows[98]? = some [144, 288, 448, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_099 : OriginalNineDispositionAt 99 := by
  intro r found
  have fixed : originalNineRows[99]? = some [144, 288, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_100 : OriginalNineDispositionAt 100 := by
  intro r found
  have fixed : originalNineRows[100]? = some [144, 288, 464, 480, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther009.length := by decide +kernel
  let e := oldOther009[0]'bound
  have included : e ∈ oldOther009 := List.getElem_mem (l := oldOther009) bound
  exact oldOther009_first_cover order e.2 included

theorem fixedOriginalNineDisposition_101 : OriginalNineDispositionAt 101 := by
  intro r found
  have fixed : originalNineRows[101]? = some [144, 304, 448, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_102 : OriginalNineDispositionAt 102 := by
  intro r found
  have fixed : originalNineRows[102]? = some [144, 320, 480, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther009.length := by decide +kernel
  let e := oldOther009[1]'bound
  have included : e ∈ oldOther009 := List.getElem_mem (l := oldOther009) bound
  exact oldOther009_first_cover order e.2 included

theorem fixedOriginalNineDisposition_103 : OriginalNineDispositionAt 103 := by
  intro r found
  have fixed : originalNineRows[103]? = some [144, 336, 480, 480, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther010.length := by decide +kernel
  let e := oldOther010[0]'bound
  have included : e ∈ oldOther010 := List.getElem_mem (l := oldOther010) bound
  exact oldOther010_first_cover order e.2 included

theorem fixedOriginalNineDisposition_104 : OriginalNineDispositionAt 104 := by
  intro r found
  have fixed : originalNineRows[104]? = some [144, 352, 400, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_105 : OriginalNineDispositionAt 105 := by
  intro r found
  have fixed : originalNineRows[105]? = some [144, 352, 416, 464, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_106 : OriginalNineDispositionAt 106 := by
  intro r found
  have fixed : originalNineRows[106]? = some [144, 384, 352, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_107 : OriginalNineDispositionAt 107 := by
  intro r found
  have fixed : originalNineRows[107]? = some [144, 384, 368, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_108 : OriginalNineDispositionAt 108 := by
  intro r found
  have fixed : originalNineRows[108]? = some [144, 416, 448, 368, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_109 : OriginalNineDispositionAt 109 := by
  intro r found
  have fixed : originalNineRows[109]? = some [160, 160, 320, 320, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_110 : OriginalNineDispositionAt 110 := by
  intro r found
  have fixed : originalNineRows[110]? = some [160, 192, 288, 320, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_111 : OriginalNineDispositionAt 111 := by
  intro r found
  have fixed : originalNineRows[111]? = some [160, 192, 320, 320, 416, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_112 : OriginalNineDispositionAt 112 := by
  intro r found
  have fixed : originalNineRows[112]? = some [160, 288, 320, 384, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_113 : OriginalNineDispositionAt 113 := by
  intro r found
  have fixed : originalNineRows[113]? = some [160, 288, 384, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_114 : OriginalNineDispositionAt 114 := by
  intro r found
  have fixed : originalNineRows[114]? = some [160, 288, 448, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_115 : OriginalNineDispositionAt 115 := by
  intro r found
  have fixed : originalNineRows[115]? = some [160, 288, 448, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_116 : OriginalNineDispositionAt 116 := by
  intro r found
  have fixed : originalNineRows[116]? = some [160, 320, 320, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_117 : OriginalNineDispositionAt 117 := by
  intro r found
  have fixed : originalNineRows[117]? = some [160, 320, 384, 384, 352, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_118 : OriginalNineDispositionAt 118 := by
  intro r found
  have fixed : originalNineRows[118]? = some [160, 320, 384, 384, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_119 : OriginalNineDispositionAt 119 := by
  intro r found
  have fixed : originalNineRows[119]? = some [160, 320, 384, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem originalNineDispositions_window004 (i : Nat) (inside : i ∈ List.range' 96 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 ∨ i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_096
  · exact fixedOriginalNineDisposition_097
  · exact fixedOriginalNineDisposition_098
  · exact fixedOriginalNineDisposition_099
  · exact fixedOriginalNineDisposition_100
  · exact fixedOriginalNineDisposition_101
  · exact fixedOriginalNineDisposition_102
  · exact fixedOriginalNineDisposition_103
  · exact fixedOriginalNineDisposition_104
  · exact fixedOriginalNineDisposition_105
  · exact fixedOriginalNineDisposition_106
  · exact fixedOriginalNineDisposition_107
  · exact fixedOriginalNineDisposition_108
  · exact fixedOriginalNineDisposition_109
  · exact fixedOriginalNineDisposition_110
  · exact fixedOriginalNineDisposition_111
  · exact fixedOriginalNineDisposition_112
  · exact fixedOriginalNineDisposition_113
  · exact fixedOriginalNineDisposition_114
  · exact fixedOriginalNineDisposition_115
  · exact fixedOriginalNineDisposition_116
  · exact fixedOriginalNineDisposition_117
  · exact fixedOriginalNineDisposition_118
  · exact fixedOriginalNineDisposition_119

#print axioms originalNineDispositions_window004

end FiniteTopology.R865SortedCorePrefix
