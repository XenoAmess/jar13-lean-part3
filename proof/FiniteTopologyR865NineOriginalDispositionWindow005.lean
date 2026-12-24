module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther010
public import FiniteTopologyR865NineOldTargetOther011

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_120 : OriginalNineDispositionAt 120 := by
  intro r found
  have fixed : originalNineRows[120]? = some [160, 320, 384, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_121 : OriginalNineDispositionAt 121 := by
  intro r found
  have fixed : originalNineRows[121]? = some [160, 320, 384, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_122 : OriginalNineDispositionAt 122 := by
  intro r found
  have fixed : originalNineRows[122]? = some [160, 320, 416, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_123 : OriginalNineDispositionAt 123 := by
  intro r found
  have fixed : originalNineRows[123]? = some [160, 320, 416, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_124 : OriginalNineDispositionAt 124 := by
  intro r found
  have fixed : originalNineRows[124]? = some [160, 320, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther010.length := by decide +kernel
  let e := oldOther010[1]'bound
  have included : e ∈ oldOther010 := List.getElem_mem (l := oldOther010) bound
  exact oldOther010_first_cover order e.2 included

theorem fixedOriginalNineDisposition_125 : OriginalNineDispositionAt 125 := by
  intro r found
  have fixed : originalNineRows[125]? = some [160, 352, 416, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_126 : OriginalNineDispositionAt 126 := by
  intro r found
  have fixed : originalNineRows[126]? = some [160, 352, 464, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther011.length := by decide +kernel
  let e := oldOther011[0]'bound
  have included : e ∈ oldOther011 := List.getElem_mem (l := oldOther011) bound
  exact oldOther011_first_cover order e.2 included

theorem fixedOriginalNineDisposition_127 : OriginalNineDispositionAt 127 := by
  intro r found
  have fixed : originalNineRows[127]? = some [160, 384, 352, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_128 : OriginalNineDispositionAt 128 := by
  intro r found
  have fixed : originalNineRows[128]? = some [160, 384, 352, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_129 : OriginalNineDispositionAt 129 := by
  intro r found
  have fixed : originalNineRows[129]? = some [160, 384, 384, 352, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_130 : OriginalNineDispositionAt 130 := by
  intro r found
  have fixed : originalNineRows[130]? = some [176, 304, 448, 448, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_131 : OriginalNineDispositionAt 131 := by
  intro r found
  have fixed : originalNineRows[131]? = some [176, 336, 416, 448, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_132 : OriginalNineDispositionAt 132 := by
  intro r found
  have fixed : originalNineRows[132]? = some [192, 192, 320, 320, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_133 : OriginalNineDispositionAt 133 := by
  intro r found
  have fixed : originalNineRows[133]? = some [192, 288, 288, 384, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_134 : OriginalNineDispositionAt 134 := by
  intro r found
  have fixed : originalNineRows[134]? = some [192, 288, 288, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_135 : OriginalNineDispositionAt 135 := by
  intro r found
  have fixed : originalNineRows[135]? = some [192, 304, 448, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_136 : OriginalNineDispositionAt 136 := by
  intro r found
  have fixed : originalNineRows[136]? = some [192, 304, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_137 : OriginalNineDispositionAt 137 := by
  intro r found
  have fixed : originalNineRows[137]? = some [192, 320, 320, 384, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_138 : OriginalNineDispositionAt 138 := by
  intro r found
  have fixed : originalNineRows[138]? = some [192, 320, 320, 384, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_139 : OriginalNineDispositionAt 139 := by
  intro r found
  have fixed : originalNineRows[139]? = some [192, 320, 320, 416, 416, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_140 : OriginalNineDispositionAt 140 := by
  intro r found
  have fixed : originalNineRows[140]? = some [192, 320, 384, 352, 416, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_141 : OriginalNineDispositionAt 141 := by
  intro r found
  have fixed : originalNineRows[141]? = some [192, 320, 384, 384, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_142 : OriginalNineDispositionAt 142 := by
  intro r found
  have fixed : originalNineRows[142]? = some [192, 320, 384, 384, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_143 : OriginalNineDispositionAt 143 := by
  intro r found
  have fixed : originalNineRows[143]? = some [192, 320, 384, 384, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem originalNineDispositions_window005 (i : Nat) (inside : i ∈ List.range' 120 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_120
  · exact fixedOriginalNineDisposition_121
  · exact fixedOriginalNineDisposition_122
  · exact fixedOriginalNineDisposition_123
  · exact fixedOriginalNineDisposition_124
  · exact fixedOriginalNineDisposition_125
  · exact fixedOriginalNineDisposition_126
  · exact fixedOriginalNineDisposition_127
  · exact fixedOriginalNineDisposition_128
  · exact fixedOriginalNineDisposition_129
  · exact fixedOriginalNineDisposition_130
  · exact fixedOriginalNineDisposition_131
  · exact fixedOriginalNineDisposition_132
  · exact fixedOriginalNineDisposition_133
  · exact fixedOriginalNineDisposition_134
  · exact fixedOriginalNineDisposition_135
  · exact fixedOriginalNineDisposition_136
  · exact fixedOriginalNineDisposition_137
  · exact fixedOriginalNineDisposition_138
  · exact fixedOriginalNineDisposition_139
  · exact fixedOriginalNineDisposition_140
  · exact fixedOriginalNineDisposition_141
  · exact fixedOriginalNineDisposition_142
  · exact fixedOriginalNineDisposition_143

#print axioms originalNineDispositions_window005

end FiniteTopology.R865SortedCorePrefix
