module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther028
public import FiniteTopologyR865NineOldTargetDeletion001
public import FiniteTopologyR865NineOldTargetOther029

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_264 : OriginalNineDispositionAt 264 := by
  intro r found
  have fixed : originalNineRows[264]? = some [288, 504, 504, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther028.length := by decide +kernel
  let e := oldOther028[0]'bound
  have included : e ∈ oldOther028 := List.getElem_mem (l := oldOther028) bound
  exact oldOther028_first_cover order e.2 included

theorem fixedOriginalNineDisposition_265 : OriginalNineDispositionAt 265 := by
  intro r found
  have fixed : originalNineRows[265]? = some [304, 304, 448, 448, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_266 : OriginalNineDispositionAt 266 := by
  intro r found
  have fixed : originalNineRows[266]? = some [304, 336, 416, 448, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_267 : OriginalNineDispositionAt 267 := by
  intro r found
  have fixed : originalNineRows[267]? = some [304, 400, 448, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_268 : OriginalNineDispositionAt 268 := by
  intro r found
  have fixed : originalNineRows[268]? = some [304, 448, 448, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_269 : OriginalNineDispositionAt 269 := by
  intro r found
  have fixed : originalNineRows[269]? = some [304, 448, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_270 : OriginalNineDispositionAt 270 := by
  intro r found
  have fixed : originalNineRows[270]? = some [304, 448, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_271 : OriginalNineDispositionAt 271 := by
  intro r found
  have fixed : originalNineRows[271]? = some [304, 448, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_272 : OriginalNineDispositionAt 272 := by
  intro r found
  have fixed : originalNineRows[272]? = some [304, 464, 480, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_273 : OriginalNineDispositionAt 273 := by
  intro r found
  have fixed : originalNineRows[273]? = some [304, 464, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_274 : OriginalNineDispositionAt 274 := by
  intro r found
  have fixed : originalNineRows[274]? = some [312, 456, 496, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_275 : OriginalNineDispositionAt 275 := by
  intro r found
  have fixed : originalNineRows[275]? = some [320, 320, 320, 384, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_276 : OriginalNineDispositionAt 276 := by
  intro r found
  have fixed : originalNineRows[276]? = some [320, 320, 384, 224, 416, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_277 : OriginalNineDispositionAt 277 := by
  intro r found
  have fixed : originalNineRows[277]? = some [320, 320, 384, 384, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_278 : OriginalNineDispositionAt 278 := by
  intro r found
  have fixed : originalNineRows[278]? = some [320, 320, 384, 384, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_279 : OriginalNineDispositionAt 279 := by
  intro r found
  have fixed : originalNineRows[279]? = some [320, 320, 384, 384, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_280 : OriginalNineDispositionAt 280 := by
  intro r found
  have fixed : originalNineRows[280]? = some [320, 320, 384, 416, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_281 : OriginalNineDispositionAt 281 := by
  intro r found
  have fixed : originalNineRows[281]? = some [320, 320, 384, 480, 480, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther028.length := by decide +kernel
  let e := oldOther028[1]'bound
  have included : e ∈ oldOther028 := List.getElem_mem (l := oldOther028) bound
  exact oldOther028_first_cover order e.2 included

theorem fixedOriginalNineDisposition_282 : OriginalNineDispositionAt 282 := by
  intro r found
  have fixed : originalNineRows[282]? = some [320, 320, 416, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_283 : OriginalNineDispositionAt 283 := by
  intro r found
  have fixed : originalNineRows[283]? = some [320, 320, 432, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[1]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_284 : OriginalNineDispositionAt 284 := by
  intro r found
  have fixed : originalNineRows[284]? = some [320, 320, 496, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther029.length := by decide +kernel
  let e := oldOther029[0]'bound
  have included : e ∈ oldOther029 := List.getElem_mem (l := oldOther029) bound
  exact oldOther029_first_cover order e.2 included

theorem fixedOriginalNineDisposition_285 : OriginalNineDispositionAt 285 := by
  intro r found
  have fixed : originalNineRows[285]? = some [320, 384, 352, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_286 : OriginalNineDispositionAt 286 := by
  intro r found
  have fixed : originalNineRows[286]? = some [320, 384, 384, 384, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_287 : OriginalNineDispositionAt 287 := by
  intro r found
  have fixed : originalNineRows[287]? = some [320, 384, 384, 384, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem originalNineDispositions_window011 (i : Nat) (inside : i ∈ List.range' 264 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 264 ∨ i = 265 ∨ i = 266 ∨ i = 267 ∨ i = 268 ∨ i = 269 ∨ i = 270 ∨ i = 271 ∨ i = 272 ∨ i = 273 ∨ i = 274 ∨ i = 275 ∨ i = 276 ∨ i = 277 ∨ i = 278 ∨ i = 279 ∨ i = 280 ∨ i = 281 ∨ i = 282 ∨ i = 283 ∨ i = 284 ∨ i = 285 ∨ i = 286 ∨ i = 287 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_264
  · exact fixedOriginalNineDisposition_265
  · exact fixedOriginalNineDisposition_266
  · exact fixedOriginalNineDisposition_267
  · exact fixedOriginalNineDisposition_268
  · exact fixedOriginalNineDisposition_269
  · exact fixedOriginalNineDisposition_270
  · exact fixedOriginalNineDisposition_271
  · exact fixedOriginalNineDisposition_272
  · exact fixedOriginalNineDisposition_273
  · exact fixedOriginalNineDisposition_274
  · exact fixedOriginalNineDisposition_275
  · exact fixedOriginalNineDisposition_276
  · exact fixedOriginalNineDisposition_277
  · exact fixedOriginalNineDisposition_278
  · exact fixedOriginalNineDisposition_279
  · exact fixedOriginalNineDisposition_280
  · exact fixedOriginalNineDisposition_281
  · exact fixedOriginalNineDisposition_282
  · exact fixedOriginalNineDisposition_283
  · exact fixedOriginalNineDisposition_284
  · exact fixedOriginalNineDisposition_285
  · exact fixedOriginalNineDisposition_286
  · exact fixedOriginalNineDisposition_287

#print axioms originalNineDispositions_window011

end FiniteTopology.R865SortedCorePrefix
