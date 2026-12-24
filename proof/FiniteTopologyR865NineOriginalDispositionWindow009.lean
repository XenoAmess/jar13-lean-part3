module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther023
public import FiniteTopologyR865NineOldTargetDeletion000
public import FiniteTopologyR865NineOldTargetOther024
public import FiniteTopologyR865NineOldTargetDeletion001

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_216 : OriginalNineDispositionAt 216 := by
  intro r found
  have fixed : originalNineRows[216]? = some [272, 464, 480, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_217 : OriginalNineDispositionAt 217 := by
  intro r found
  have fixed : originalNineRows[217]? = some [272, 464, 480, 480, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther023.length := by decide +kernel
  let e := oldOther023[1]'bound
  have included : e ∈ oldOther023 := List.getElem_mem (l := oldOther023) bound
  exact oldOther023_first_cover order e.2 included

theorem fixedOriginalNineDisposition_218 : OriginalNineDispositionAt 218 := by
  intro r found
  have fixed : originalNineRows[218]? = some [272, 464, 480, 480, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 16 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[16]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_219 : OriginalNineDispositionAt 219 := by
  intro r found
  have fixed : originalNineRows[219]? = some [272, 480, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_220 : OriginalNineDispositionAt 220 := by
  intro r found
  have fixed : originalNineRows[220]? = some [272, 480, 480, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 17 < oldDeletion000.length := by decide +kernel
  let e := oldDeletion000[17]'bound
  have included : e ∈ oldDeletion000 := List.getElem_mem (l := oldDeletion000) bound
  exact oldDeletion000_first_cover order e.2 included

theorem fixedOriginalNineDisposition_221 : OriginalNineDispositionAt 221 := by
  intro r found
  have fixed : originalNineRows[221]? = some [272, 480, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_222 : OriginalNineDispositionAt 222 := by
  intro r found
  have fixed : originalNineRows[222]? = some [272, 480, 496, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther024.length := by decide +kernel
  let e := oldOther024[0]'bound
  have included : e ∈ oldOther024 := List.getElem_mem (l := oldOther024) bound
  exact oldOther024_first_cover order e.2 included

theorem fixedOriginalNineDisposition_223 : OriginalNineDispositionAt 223 := by
  intro r found
  have fixed : originalNineRows[223]? = some [280, 480, 504, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_224 : OriginalNineDispositionAt 224 := by
  intro r found
  have fixed : originalNineRows[224]? = some [280, 480, 504, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[0]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_225 : OriginalNineDispositionAt 225 := by
  intro r found
  have fixed : originalNineRows[225]? = some [280, 488, 496, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_226 : OriginalNineDispositionAt 226 := by
  intro r found
  have fixed : originalNineRows[226]? = some [280, 488, 496, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther024.length := by decide +kernel
  let e := oldOther024[1]'bound
  have included : e ∈ oldOther024 := List.getElem_mem (l := oldOther024) bound
  exact oldOther024_first_cover order e.2 included

theorem fixedOriginalNineDisposition_227 : OriginalNineDispositionAt 227 := by
  intro r found
  have fixed : originalNineRows[227]? = some [288, 192, 320, 384, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_228 : OriginalNineDispositionAt 228 := by
  intro r found
  have fixed : originalNineRows[228]? = some [288, 192, 320, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_229 : OriginalNineDispositionAt 229 := by
  intro r found
  have fixed : originalNineRows[229]? = some [288, 288, 192, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_230 : OriginalNineDispositionAt 230 := by
  intro r found
  have fixed : originalNineRows[230]? = some [288, 288, 224, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_231 : OriginalNineDispositionAt 231 := by
  intro r found
  have fixed : originalNineRows[231]? = some [288, 288, 320, 384, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_232 : OriginalNineDispositionAt 232 := by
  intro r found
  have fixed : originalNineRows[232]? = some [288, 288, 384, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_233 : OriginalNineDispositionAt 233 := by
  intro r found
  have fixed : originalNineRows[233]? = some [288, 288, 448, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_234 : OriginalNineDispositionAt 234 := by
  intro r found
  have fixed : originalNineRows[234]? = some [288, 288, 448, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_235 : OriginalNineDispositionAt 235 := by
  intro r found
  have fixed : originalNineRows[235]? = some [288, 320, 224, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_236 : OriginalNineDispositionAt 236 := by
  intro r found
  have fixed : originalNineRows[236]? = some [288, 320, 384, 224, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_237 : OriginalNineDispositionAt 237 := by
  intro r found
  have fixed : originalNineRows[237]? = some [288, 320, 384, 224, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_238 : OriginalNineDispositionAt 238 := by
  intro r found
  have fixed : originalNineRows[238]? = some [288, 320, 384, 384, 224, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_239 : OriginalNineDispositionAt 239 := by
  intro r found
  have fixed : originalNineRows[239]? = some [288, 320, 384, 384, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem originalNineDispositions_window009 (i : Nat) (inside : i ∈ List.range' 216 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 216 ∨ i = 217 ∨ i = 218 ∨ i = 219 ∨ i = 220 ∨ i = 221 ∨ i = 222 ∨ i = 223 ∨ i = 224 ∨ i = 225 ∨ i = 226 ∨ i = 227 ∨ i = 228 ∨ i = 229 ∨ i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 233 ∨ i = 234 ∨ i = 235 ∨ i = 236 ∨ i = 237 ∨ i = 238 ∨ i = 239 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_216
  · exact fixedOriginalNineDisposition_217
  · exact fixedOriginalNineDisposition_218
  · exact fixedOriginalNineDisposition_219
  · exact fixedOriginalNineDisposition_220
  · exact fixedOriginalNineDisposition_221
  · exact fixedOriginalNineDisposition_222
  · exact fixedOriginalNineDisposition_223
  · exact fixedOriginalNineDisposition_224
  · exact fixedOriginalNineDisposition_225
  · exact fixedOriginalNineDisposition_226
  · exact fixedOriginalNineDisposition_227
  · exact fixedOriginalNineDisposition_228
  · exact fixedOriginalNineDisposition_229
  · exact fixedOriginalNineDisposition_230
  · exact fixedOriginalNineDisposition_231
  · exact fixedOriginalNineDisposition_232
  · exact fixedOriginalNineDisposition_233
  · exact fixedOriginalNineDisposition_234
  · exact fixedOriginalNineDisposition_235
  · exact fixedOriginalNineDisposition_236
  · exact fixedOriginalNineDisposition_237
  · exact fixedOriginalNineDisposition_238
  · exact fixedOriginalNineDisposition_239

#print axioms originalNineDispositions_window009

end FiniteTopology.R865SortedCorePrefix
