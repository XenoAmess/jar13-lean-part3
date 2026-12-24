module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther044
public import FiniteTopologyR865NineOldTargetOther045
public import FiniteTopologyR865NineOldTargetOther046
public import FiniteTopologyR865NineOldTargetOther047
public import FiniteTopologyR865NineOldTargetOther048
public import FiniteTopologyR865NineOldTargetOther049
public import FiniteTopologyR865NineOldTargetOther050

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_336 : OriginalNineDispositionAt 336 := by
  intro r found
  have fixed : originalNineRows[336]? = some [336, 400, 480, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_337 : OriginalNineDispositionAt 337 := by
  intro r found
  have fixed : originalNineRows[337]? = some [336, 400, 480, 480, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther044.length := by decide +kernel
  let e := oldOther044[1]'bound
  have included : e ∈ oldOther044 := List.getElem_mem (l := oldOther044) bound
  exact oldOther044_first_cover order e.2 included

theorem fixedOriginalNineDisposition_338 : OriginalNineDispositionAt 338 := by
  intro r found
  have fixed : originalNineRows[338]? = some [336, 416, 448, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_339 : OriginalNineDispositionAt 339 := by
  intro r found
  have fixed : originalNineRows[339]? = some [336, 416, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_340 : OriginalNineDispositionAt 340 := by
  intro r found
  have fixed : originalNineRows[340]? = some [336, 448, 432, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_341 : OriginalNineDispositionAt 341 := by
  intro r found
  have fixed : originalNineRows[341]? = some [336, 448, 432, 480, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther045.length := by decide +kernel
  let e := oldOther045[0]'bound
  have included : e ∈ oldOther045 := List.getElem_mem (l := oldOther045) bound
  exact oldOther045_first_cover order e.2 included

theorem fixedOriginalNineDisposition_342 : OriginalNineDispositionAt 342 := by
  intro r found
  have fixed : originalNineRows[342]? = some [336, 448, 480, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther045.length := by decide +kernel
  let e := oldOther045[1]'bound
  have included : e ∈ oldOther045 := List.getElem_mem (l := oldOther045) bound
  exact oldOther045_first_cover order e.2 included

theorem fixedOriginalNineDisposition_343 : OriginalNineDispositionAt 343 := by
  intro r found
  have fixed : originalNineRows[343]? = some [336, 464, 480, 480, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther046.length := by decide +kernel
  let e := oldOther046[0]'bound
  have included : e ∈ oldOther046 := List.getElem_mem (l := oldOther046) bound
  exact oldOther046_first_cover order e.2 included

theorem fixedOriginalNineDisposition_344 : OriginalNineDispositionAt 344 := by
  intro r found
  have fixed : originalNineRows[344]? = some [352, 400, 400, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_345 : OriginalNineDispositionAt 345 := by
  intro r found
  have fixed : originalNineRows[345]? = some [352, 416, 416, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_346 : OriginalNineDispositionAt 346 := by
  intro r found
  have fixed : originalNineRows[346]? = some [352, 416, 448, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_347 : OriginalNineDispositionAt 347 := by
  intro r found
  have fixed : originalNineRows[347]? = some [352, 416, 448, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_348 : OriginalNineDispositionAt 348 := by
  intro r found
  have fixed : originalNineRows[348]? = some [352, 416, 448, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_349 : OriginalNineDispositionAt 349 := by
  intro r found
  have fixed : originalNineRows[349]? = some [352, 416, 464, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_350 : OriginalNineDispositionAt 350 := by
  intro r found
  have fixed : originalNineRows[350]? = some [352, 416, 464, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther046.length := by decide +kernel
  let e := oldOther046[1]'bound
  have included : e ∈ oldOther046 := List.getElem_mem (l := oldOther046) bound
  exact oldOther046_first_cover order e.2 included

theorem fixedOriginalNineDisposition_351 : OriginalNineDispositionAt 351 := by
  intro r found
  have fixed : originalNineRows[351]? = some [352, 416, 496, 496, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther047.length := by decide +kernel
  let e := oldOther047[0]'bound
  have included : e ∈ oldOther047 := List.getElem_mem (l := oldOther047) bound
  exact oldOther047_first_cover order e.2 included

theorem fixedOriginalNineDisposition_352 : OriginalNineDispositionAt 352 := by
  intro r found
  have fixed : originalNineRows[352]? = some [352, 432, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_353 : OriginalNineDispositionAt 353 := by
  intro r found
  have fixed : originalNineRows[353]? = some [352, 432, 464, 480, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther047.length := by decide +kernel
  let e := oldOther047[1]'bound
  have included : e ∈ oldOther047 := List.getElem_mem (l := oldOther047) bound
  exact oldOther047_first_cover order e.2 included

theorem fixedOriginalNineDisposition_354 : OriginalNineDispositionAt 354 := by
  intro r found
  have fixed : originalNineRows[354]? = some [352, 448, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther048.length := by decide +kernel
  let e := oldOther048[0]'bound
  have included : e ∈ oldOther048 := List.getElem_mem (l := oldOther048) bound
  exact oldOther048_first_cover order e.2 included

theorem fixedOriginalNineDisposition_355 : OriginalNineDispositionAt 355 := by
  intro r found
  have fixed : originalNineRows[355]? = some [352, 464, 480, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther048.length := by decide +kernel
  let e := oldOther048[1]'bound
  have included : e ∈ oldOther048 := List.getElem_mem (l := oldOther048) bound
  exact oldOther048_first_cover order e.2 included

theorem fixedOriginalNineDisposition_356 : OriginalNineDispositionAt 356 := by
  intro r found
  have fixed : originalNineRows[356]? = some [352, 480, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther049.length := by decide +kernel
  let e := oldOther049[0]'bound
  have included : e ∈ oldOther049 := List.getElem_mem (l := oldOther049) bound
  exact oldOther049_first_cover order e.2 included

theorem fixedOriginalNineDisposition_357 : OriginalNineDispositionAt 357 := by
  intro r found
  have fixed : originalNineRows[357]? = some [352, 504, 504, 384, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther049.length := by decide +kernel
  let e := oldOther049[1]'bound
  have included : e ∈ oldOther049 := List.getElem_mem (l := oldOther049) bound
  exact oldOther049_first_cover order e.2 included

theorem fixedOriginalNineDisposition_358 : OriginalNineDispositionAt 358 := by
  intro r found
  have fixed : originalNineRows[358]? = some [352, 504, 504, 384, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther050.length := by decide +kernel
  let e := oldOther050[0]'bound
  have included : e ∈ oldOther050 := List.getElem_mem (l := oldOther050) bound
  exact oldOther050_first_cover order e.2 included

theorem fixedOriginalNineDisposition_359 : OriginalNineDispositionAt 359 := by
  intro r found
  have fixed : originalNineRows[359]? = some [352, 504, 504, 384, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther050.length := by decide +kernel
  let e := oldOther050[1]'bound
  have included : e ∈ oldOther050 := List.getElem_mem (l := oldOther050) bound
  exact oldOther050_first_cover order e.2 included

theorem originalNineDispositions_window014 (i : Nat) (inside : i ∈ List.range' 336 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 336 ∨ i = 337 ∨ i = 338 ∨ i = 339 ∨ i = 340 ∨ i = 341 ∨ i = 342 ∨ i = 343 ∨ i = 344 ∨ i = 345 ∨ i = 346 ∨ i = 347 ∨ i = 348 ∨ i = 349 ∨ i = 350 ∨ i = 351 ∨ i = 352 ∨ i = 353 ∨ i = 354 ∨ i = 355 ∨ i = 356 ∨ i = 357 ∨ i = 358 ∨ i = 359 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_336
  · exact fixedOriginalNineDisposition_337
  · exact fixedOriginalNineDisposition_338
  · exact fixedOriginalNineDisposition_339
  · exact fixedOriginalNineDisposition_340
  · exact fixedOriginalNineDisposition_341
  · exact fixedOriginalNineDisposition_342
  · exact fixedOriginalNineDisposition_343
  · exact fixedOriginalNineDisposition_344
  · exact fixedOriginalNineDisposition_345
  · exact fixedOriginalNineDisposition_346
  · exact fixedOriginalNineDisposition_347
  · exact fixedOriginalNineDisposition_348
  · exact fixedOriginalNineDisposition_349
  · exact fixedOriginalNineDisposition_350
  · exact fixedOriginalNineDisposition_351
  · exact fixedOriginalNineDisposition_352
  · exact fixedOriginalNineDisposition_353
  · exact fixedOriginalNineDisposition_354
  · exact fixedOriginalNineDisposition_355
  · exact fixedOriginalNineDisposition_356
  · exact fixedOriginalNineDisposition_357
  · exact fixedOriginalNineDisposition_358
  · exact fixedOriginalNineDisposition_359

#print axioms originalNineDispositions_window014

end FiniteTopology.R865SortedCorePrefix
