module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther011
public import FiniteTopologyR865NineOldTargetOther012
public import FiniteTopologyR865NineOldTargetOther013
public import FiniteTopologyR865NineOldTargetDeletion000
public import FiniteTopologyR865NineOldTargetOther014
public import FiniteTopologyR865NineOldTargetOther015
public import FiniteTopologyR865NineOldTargetOther016

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_144 : OriginalNineDispositionAt 144 := by
  intro r found
  have fixed : originalNineRows[144]? = some [192, 320, 384, 416, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_145 : OriginalNineDispositionAt 145 := by
  intro r found
  have fixed : originalNineRows[145]? = some [192, 320, 384, 448, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_146 : OriginalNineDispositionAt 146 := by
  intro r found
  have fixed : originalNineRows[146]? = some [192, 320, 384, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_147 : OriginalNineDispositionAt 147 := by
  intro r found
  have fixed : originalNineRows[147]? = some [192, 320, 384, 480, 480, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther011.length := by decide +kernel
  let e := oldOther011[1]'bound
  have included : e ∈ oldOther011 := List.getElem_mem (l := oldOther011) bound
  exact oldOther011_first_cover order e.2 included

theorem fixedOriginalNineDisposition_148 : OriginalNineDispositionAt 148 := by
  intro r found
  have fixed : originalNineRows[148]? = some [192, 320, 416, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_149 : OriginalNineDispositionAt 149 := by
  intro r found
  have fixed : originalNineRows[149]? = some [192, 320, 416, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_150 : OriginalNineDispositionAt 150 := by
  intro r found
  have fixed : originalNineRows[150]? = some [192, 320, 416, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_151 : OriginalNineDispositionAt 151 := by
  intro r found
  have fixed : originalNineRows[151]? = some [192, 320, 432, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_152 : OriginalNineDispositionAt 152 := by
  intro r found
  have fixed : originalNineRows[152]? = some [192, 320, 432, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther012.length := by decide +kernel
  let e := oldOther012[0]'bound
  have included : e ∈ oldOther012 := List.getElem_mem (l := oldOther012) bound
  exact oldOther012_first_cover order e.2 included

theorem fixedOriginalNineDisposition_153 : OriginalNineDispositionAt 153 := by
  intro r found
  have fixed : originalNineRows[153]? = some [192, 320, 432, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther012.length := by decide +kernel
  let e := oldOther012[1]'bound
  have included : e ∈ oldOther012 := List.getElem_mem (l := oldOther012) bound
  exact oldOther012_first_cover order e.2 included

theorem fixedOriginalNineDisposition_154 : OriginalNineDispositionAt 154 := by
  intro r found
  have fixed : originalNineRows[154]? = some [192, 320, 448, 480, 480, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther013.length := by decide +kernel
  let e := oldOther013[0]'bound
  have included : e ∈ oldOther013 := List.getElem_mem (l := oldOther013) bound
  exact oldOther013_first_cover order e.2 included

theorem fixedOriginalNineDisposition_155 : OriginalNineDispositionAt 155 := by
  intro r found
  have fixed : originalNineRows[155]? = some [192, 320, 480, 480, 480, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 3 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[3]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_156 : OriginalNineDispositionAt 156 := by
  intro r found
  have fixed : originalNineRows[156]? = some [192, 320, 496, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther013.length := by decide +kernel
  let e := oldOther013[1]'bound
  have included : e ∈ oldOther013 := List.getElem_mem (l := oldOther013) bound
  exact oldOther013_first_cover order e.2 included

theorem fixedOriginalNineDisposition_157 : OriginalNineDispositionAt 157 := by
  intro r found
  have fixed : originalNineRows[157]? = some [192, 320, 496, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther014.length := by decide +kernel
  let e := oldOther014[0]'bound
  have included : e ∈ oldOther014 := List.getElem_mem (l := oldOther014) bound
  exact oldOther014_first_cover order e.2 included

theorem fixedOriginalNineDisposition_158 : OriginalNineDispositionAt 158 := by
  intro r found
  have fixed : originalNineRows[158]? = some [192, 320, 496, 496, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther014.length := by decide +kernel
  let e := oldOther014[1]'bound
  have included : e ∈ oldOther014 := List.getElem_mem (l := oldOther014) bound
  exact oldOther014_first_cover order e.2 included

theorem fixedOriginalNineDisposition_159 : OriginalNineDispositionAt 159 := by
  intro r found
  have fixed : originalNineRows[159]? = some [192, 336, 416, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_160 : OriginalNineDispositionAt 160 := by
  intro r found
  have fixed : originalNineRows[160]? = some [192, 336, 432, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_161 : OriginalNineDispositionAt 161 := by
  intro r found
  have fixed : originalNineRows[161]? = some [192, 336, 432, 480, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther015.length := by decide +kernel
  let e := oldOther015[0]'bound
  have included : e ∈ oldOther015 := List.getElem_mem (l := oldOther015) bound
  exact oldOther015_first_cover order e.2 included

theorem fixedOriginalNineDisposition_162 : OriginalNineDispositionAt 162 := by
  intro r found
  have fixed : originalNineRows[162]? = some [192, 336, 480, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther015.length := by decide +kernel
  let e := oldOther015[1]'bound
  have included : e ∈ oldOther015 := List.getElem_mem (l := oldOther015) bound
  exact oldOther015_first_cover order e.2 included

theorem fixedOriginalNineDisposition_163 : OriginalNineDispositionAt 163 := by
  intro r found
  have fixed : originalNineRows[163]? = some [192, 352, 416, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_164 : OriginalNineDispositionAt 164 := by
  intro r found
  have fixed : originalNineRows[164]? = some [192, 352, 416, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_165 : OriginalNineDispositionAt 165 := by
  intro r found
  have fixed : originalNineRows[165]? = some [192, 352, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther016.length := by decide +kernel
  let e := oldOther016[0]'bound
  have included : e ∈ oldOther016 := List.getElem_mem (l := oldOther016) bound
  exact oldOther016_first_cover order e.2 included

theorem fixedOriginalNineDisposition_166 : OriginalNineDispositionAt 166 := by
  intro r found
  have fixed : originalNineRows[166]? = some [192, 384, 352, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_167 : OriginalNineDispositionAt 167 := by
  intro r found
  have fixed : originalNineRows[167]? = some [192, 384, 384, 352, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem originalNineDispositions_window006 (i : Nat) (inside : i ∈ List.range' 144 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 ∨ i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_144
  · exact fixedOriginalNineDisposition_145
  · exact fixedOriginalNineDisposition_146
  · exact fixedOriginalNineDisposition_147
  · exact fixedOriginalNineDisposition_148
  · exact fixedOriginalNineDisposition_149
  · exact fixedOriginalNineDisposition_150
  · exact fixedOriginalNineDisposition_151
  · exact fixedOriginalNineDisposition_152
  · exact fixedOriginalNineDisposition_153
  · exact fixedOriginalNineDisposition_154
  · exact fixedOriginalNineDisposition_155
  · exact fixedOriginalNineDisposition_156
  · exact fixedOriginalNineDisposition_157
  · exact fixedOriginalNineDisposition_158
  · exact fixedOriginalNineDisposition_159
  · exact fixedOriginalNineDisposition_160
  · exact fixedOriginalNineDisposition_161
  · exact fixedOriginalNineDisposition_162
  · exact fixedOriginalNineDisposition_163
  · exact fixedOriginalNineDisposition_164
  · exact fixedOriginalNineDisposition_165
  · exact fixedOriginalNineDisposition_166
  · exact fixedOriginalNineDisposition_167

#print axioms originalNineDispositions_window006

end FiniteTopology.R865SortedCorePrefix
