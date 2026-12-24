module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetDeletion000
public import FiniteTopologyR865NineOldTargetOther016
public import FiniteTopologyR865NineOldTargetOther017
public import FiniteTopologyR865NineOldTargetOther018
public import FiniteTopologyR865NineOldTargetOther019
public import FiniteTopologyR865NineOldTargetOther020

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_168 : OriginalNineDispositionAt 168 := by
  intro r found
  have fixed : originalNineRows[168]? = some [192, 384, 384, 480, 480, 320, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 4 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[4]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_169 : OriginalNineDispositionAt 169 := by
  intro r found
  have fixed : originalNineRows[169]? = some [192, 384, 496, 496, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 5 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[5]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_170 : OriginalNineDispositionAt 170 := by
  intro r found
  have fixed : originalNineRows[170]? = some [192, 448, 368, 432, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_171 : OriginalNineDispositionAt 171 := by
  intro r found
  have fixed : originalNineRows[171]? = some [192, 448, 496, 496, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther016.length := by decide +kernel
  let e := oldOther016[1]'bound
  have included : e ∈ oldOther016 := List.getElem_mem (l := oldOther016) bound
  exact oldOther016_first_cover order e.2 included

theorem fixedOriginalNineDisposition_172 : OriginalNineDispositionAt 172 := by
  intro r found
  have fixed : originalNineRows[172]? = some [192, 464, 480, 496, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther017.length := by decide +kernel
  let e := oldOther017[0]'bound
  have included : e ∈ oldOther017 := List.getElem_mem (l := oldOther017) bound
  exact oldOther017_first_cover order e.2 included

theorem fixedOriginalNineDisposition_173 : OriginalNineDispositionAt 173 := by
  intro r found
  have fixed : originalNineRows[173]? = some [192, 480, 496, 496, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 6 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[6]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_174 : OriginalNineDispositionAt 174 := by
  intro r found
  have fixed : originalNineRows[174]? = some [192, 496, 496, 496, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 7 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[7]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_175 : OriginalNineDispositionAt 175 := by
  intro r found
  have fixed : originalNineRows[175]? = some [192, 504, 504, 0, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther017.length := by decide +kernel
  let e := oldOther017[1]'bound
  have included : e ∈ oldOther017 := List.getElem_mem (l := oldOther017) bound
  exact oldOther017_first_cover order e.2 included

theorem fixedOriginalNineDisposition_176 : OriginalNineDispositionAt 176 := by
  intro r found
  have fixed : originalNineRows[176]? = some [192, 504, 504, 320, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 8 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[8]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_177 : OriginalNineDispositionAt 177 := by
  intro r found
  have fixed : originalNineRows[177]? = some [192, 504, 504, 320, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther018.length := by decide +kernel
  let e := oldOther018[0]'bound
  have included : e ∈ oldOther018 := List.getElem_mem (l := oldOther018) bound
  exact oldOther018_first_cover order e.2 included

theorem fixedOriginalNineDisposition_178 : OriginalNineDispositionAt 178 := by
  intro r found
  have fixed : originalNineRows[178]? = some [200, 496, 504, 0, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 9 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[9]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_179 : OriginalNineDispositionAt 179 := by
  intro r found
  have fixed : originalNineRows[179]? = some [208, 336, 416, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_180 : OriginalNineDispositionAt 180 := by
  intro r found
  have fixed : originalNineRows[180]? = some [208, 336, 480, 480, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther018.length := by decide +kernel
  let e := oldOther018[1]'bound
  have included : e ∈ oldOther018 := List.getElem_mem (l := oldOther018) bound
  exact oldOther018_first_cover order e.2 included

theorem fixedOriginalNineDisposition_181 : OriginalNineDispositionAt 181 := by
  intro r found
  have fixed : originalNineRows[181]? = some [208, 352, 448, 432, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_182 : OriginalNineDispositionAt 182 := by
  intro r found
  have fixed : originalNineRows[182]? = some [224, 352, 416, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_183 : OriginalNineDispositionAt 183 := by
  intro r found
  have fixed : originalNineRows[183]? = some [224, 352, 416, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_184 : OriginalNineDispositionAt 184 := by
  intro r found
  have fixed : originalNineRows[184]? = some [224, 352, 432, 464, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_185 : OriginalNineDispositionAt 185 := by
  intro r found
  have fixed : originalNineRows[185]? = some [224, 352, 432, 464, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther019.length := by decide +kernel
  let e := oldOther019[0]'bound
  have included : e ∈ oldOther019 := List.getElem_mem (l := oldOther019) bound
  exact oldOther019_first_cover order e.2 included

theorem fixedOriginalNineDisposition_186 : OriginalNineDispositionAt 186 := by
  intro r found
  have fixed : originalNineRows[186]? = some [224, 352, 464, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther019.length := by decide +kernel
  let e := oldOther019[1]'bound
  have included : e ∈ oldOther019 := List.getElem_mem (l := oldOther019) bound
  exact oldOther019_first_cover order e.2 included

theorem fixedOriginalNineDisposition_187 : OriginalNineDispositionAt 187 := by
  intro r found
  have fixed : originalNineRows[187]? = some [224, 352, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther020.length := by decide +kernel
  let e := oldOther020[0]'bound
  have included : e ∈ oldOther020 := List.getElem_mem (l := oldOther020) bound
  exact oldOther020_first_cover order e.2 included

theorem fixedOriginalNineDisposition_188 : OriginalNineDispositionAt 188 := by
  intro r found
  have fixed : originalNineRows[188]? = some [224, 504, 504, 288, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 10 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[10]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_189 : OriginalNineDispositionAt 189 := by
  intro r found
  have fixed : originalNineRows[189]? = some [224, 504, 504, 320, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther020.length := by decide +kernel
  let e := oldOther020[1]'bound
  have included : e ∈ oldOther020 := List.getElem_mem (l := oldOther020) bound
  exact oldOther020_first_cover order e.2 included

theorem fixedOriginalNineDisposition_190 : OriginalNineDispositionAt 190 := by
  intro r found
  have fixed : originalNineRows[190]? = some [264, 496, 504, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_191 : OriginalNineDispositionAt 191 := by
  intro r found
  have fixed : originalNineRows[191]? = some [264, 496, 504, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 11 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[11]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem originalNineDispositions_window007 (i : Nat) (inside : i ∈ List.range' 168 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 168 ∨ i = 169 ∨ i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 ∨ i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 ∨ i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 ∨ i = 190 ∨ i = 191 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_168
  · exact fixedOriginalNineDisposition_169
  · exact fixedOriginalNineDisposition_170
  · exact fixedOriginalNineDisposition_171
  · exact fixedOriginalNineDisposition_172
  · exact fixedOriginalNineDisposition_173
  · exact fixedOriginalNineDisposition_174
  · exact fixedOriginalNineDisposition_175
  · exact fixedOriginalNineDisposition_176
  · exact fixedOriginalNineDisposition_177
  · exact fixedOriginalNineDisposition_178
  · exact fixedOriginalNineDisposition_179
  · exact fixedOriginalNineDisposition_180
  · exact fixedOriginalNineDisposition_181
  · exact fixedOriginalNineDisposition_182
  · exact fixedOriginalNineDisposition_183
  · exact fixedOriginalNineDisposition_184
  · exact fixedOriginalNineDisposition_185
  · exact fixedOriginalNineDisposition_186
  · exact fixedOriginalNineDisposition_187
  · exact fixedOriginalNineDisposition_188
  · exact fixedOriginalNineDisposition_189
  · exact fixedOriginalNineDisposition_190
  · exact fixedOriginalNineDisposition_191

#print axioms originalNineDispositions_window007

end FiniteTopology.R865SortedCorePrefix
