module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetDeletion000
public import FiniteTopologyR865NineOldTargetOther021
public import FiniteTopologyR865NineOldTargetOther022
public import FiniteTopologyR865NineOldTargetOther023

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_192 : OriginalNineDispositionAt 192 := by
  intro r found
  have fixed : originalNineRows[192]? = some [264, 496, 504, 0, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 12 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[12]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_193 : OriginalNineDispositionAt 193 := by
  intro r found
  have fixed : originalNineRows[193]? = some [264, 496, 504, 0, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 13 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[13]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_194 : OriginalNineDispositionAt 194 := by
  intro r found
  have fixed : originalNineRows[194]? = some [272, 112, 416, 448, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_195 : OriginalNineDispositionAt 195 := by
  intro r found
  have fixed : originalNineRows[195]? = some [272, 224, 304, 448, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_196 : OriginalNineDispositionAt 196 := by
  intro r found
  have fixed : originalNineRows[196]? = some [272, 272, 224, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_197 : OriginalNineDispositionAt 197 := by
  intro r found
  have fixed : originalNineRows[197]? = some [272, 272, 480, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_198 : OriginalNineDispositionAt 198 := by
  intro r found
  have fixed : originalNineRows[198]? = some [272, 272, 480, 480, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther021.length := by decide +kernel
  let e := oldOther021[0]'bound
  have included : e ∈ oldOther021 := List.getElem_mem (l := oldOther021) bound
  exact oldOther021_first_cover order e.2 included

theorem fixedOriginalNineDisposition_199 : OriginalNineDispositionAt 199 := by
  intro r found
  have fixed : originalNineRows[199]? = some [272, 288, 208, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_200 : OriginalNineDispositionAt 200 := by
  intro r found
  have fixed : originalNineRows[200]? = some [272, 288, 448, 240, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_201 : OriginalNineDispositionAt 201 := by
  intro r found
  have fixed : originalNineRows[201]? = some [272, 288, 448, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_202 : OriginalNineDispositionAt 202 := by
  intro r found
  have fixed : originalNineRows[202]? = some [272, 288, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_203 : OriginalNineDispositionAt 203 := by
  intro r found
  have fixed : originalNineRows[203]? = some [272, 304, 448, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_204 : OriginalNineDispositionAt 204 := by
  intro r found
  have fixed : originalNineRows[204]? = some [272, 352, 416, 464, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_205 : OriginalNineDispositionAt 205 := by
  intro r found
  have fixed : originalNineRows[205]? = some [272, 384, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_206 : OriginalNineDispositionAt 206 := by
  intro r found
  have fixed : originalNineRows[206]? = some [272, 384, 480, 496, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther021.length := by decide +kernel
  let e := oldOther021[1]'bound
  have included : e ∈ oldOther021 := List.getElem_mem (l := oldOther021) bound
  exact oldOther021_first_cover order e.2 included

theorem fixedOriginalNineDisposition_207 : OriginalNineDispositionAt 207 := by
  intro r found
  have fixed : originalNineRows[207]? = some [272, 384, 480, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 14 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[14]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_208 : OriginalNineDispositionAt 208 := by
  intro r found
  have fixed : originalNineRows[208]? = some [272, 400, 480, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_209 : OriginalNineDispositionAt 209 := by
  intro r found
  have fixed : originalNineRows[209]? = some [272, 400, 480, 480, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther022.length := by decide +kernel
  let e := oldOther022[0]'bound
  have included : e ∈ oldOther022 := List.getElem_mem (l := oldOther022) bound
  exact oldOther022_first_cover order e.2 included

theorem fixedOriginalNineDisposition_210 : OriginalNineDispositionAt 210 := by
  intro r found
  have fixed : originalNineRows[210]? = some [272, 400, 480, 480, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 15 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[15]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_211 : OriginalNineDispositionAt 211 := by
  intro r found
  have fixed : originalNineRows[211]? = some [272, 416, 448, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_212 : OriginalNineDispositionAt 212 := by
  intro r found
  have fixed : originalNineRows[212]? = some [272, 416, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_213 : OriginalNineDispositionAt 213 := by
  intro r found
  have fixed : originalNineRows[213]? = some [272, 416, 464, 480, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther022.length := by decide +kernel
  let e := oldOther022[1]'bound
  have included : e ∈ oldOther022 := List.getElem_mem (l := oldOther022) bound
  exact oldOther022_first_cover order e.2 included

theorem fixedOriginalNineDisposition_214 : OriginalNineDispositionAt 214 := by
  intro r found
  have fixed : originalNineRows[214]? = some [272, 448, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_215 : OriginalNineDispositionAt 215 := by
  intro r found
  have fixed : originalNineRows[215]? = some [272, 448, 480, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther023.length := by decide +kernel
  let e := oldOther023[0]'bound
  have included : e ∈ oldOther023 := List.getElem_mem (l := oldOther023) bound
  exact oldOther023_first_cover order e.2 included

theorem originalNineDispositions_window008 (i : Nat) (inside : i ∈ List.range' 192 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 ∨ i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 ∨ i = 208 ∨ i = 209 ∨ i = 210 ∨ i = 211 ∨ i = 212 ∨ i = 213 ∨ i = 214 ∨ i = 215 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_192
  · exact fixedOriginalNineDisposition_193
  · exact fixedOriginalNineDisposition_194
  · exact fixedOriginalNineDisposition_195
  · exact fixedOriginalNineDisposition_196
  · exact fixedOriginalNineDisposition_197
  · exact fixedOriginalNineDisposition_198
  · exact fixedOriginalNineDisposition_199
  · exact fixedOriginalNineDisposition_200
  · exact fixedOriginalNineDisposition_201
  · exact fixedOriginalNineDisposition_202
  · exact fixedOriginalNineDisposition_203
  · exact fixedOriginalNineDisposition_204
  · exact fixedOriginalNineDisposition_205
  · exact fixedOriginalNineDisposition_206
  · exact fixedOriginalNineDisposition_207
  · exact fixedOriginalNineDisposition_208
  · exact fixedOriginalNineDisposition_209
  · exact fixedOriginalNineDisposition_210
  · exact fixedOriginalNineDisposition_211
  · exact fixedOriginalNineDisposition_212
  · exact fixedOriginalNineDisposition_213
  · exact fixedOriginalNineDisposition_214
  · exact fixedOriginalNineDisposition_215

#print axioms originalNineDispositions_window008

end FiniteTopology.R865SortedCorePrefix
