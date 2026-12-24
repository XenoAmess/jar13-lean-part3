module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther051
public import FiniteTopologyR865NineOldTargetOther052

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_360 : OriginalNineDispositionAt 360 := by
  intro r found
  have fixed : originalNineRows[360]? = some [352, 504, 504, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther051.length := by decide +kernel
  let e := oldOther051[0]'bound
  have included : e ∈ oldOther051 := List.getElem_mem (l := oldOther051) bound
  exact oldOther051_first_cover order e.2 included

theorem fixedOriginalNineDisposition_361 : OriginalNineDispositionAt 361 := by
  intro r found
  have fixed : originalNineRows[361]? = some [368, 432, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_362 : OriginalNineDispositionAt 362 := by
  intro r found
  have fixed : originalNineRows[362]? = some [384, 112, 400, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_363 : OriginalNineDispositionAt 363 := by
  intro r found
  have fixed : originalNineRows[363]? = some [384, 176, 336, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_364 : OriginalNineDispositionAt 364 := by
  intro r found
  have fixed : originalNineRows[364]? = some [384, 176, 448, 368, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_365 : OriginalNineDispositionAt 365 := by
  intro r found
  have fixed : originalNineRows[365]? = some [384, 224, 352, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_366 : OriginalNineDispositionAt 366 := by
  intro r found
  have fixed : originalNineRows[366]? = some [384, 304, 448, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_367 : OriginalNineDispositionAt 367 := by
  intro r found
  have fixed : originalNineRows[367]? = some [384, 304, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_368 : OriginalNineDispositionAt 368 := by
  intro r found
  have fixed : originalNineRows[368]? = some [384, 304, 464, 480, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther051.length := by decide +kernel
  let e := oldOther051[1]'bound
  have included : e ∈ oldOther051 := List.getElem_mem (l := oldOther051) bound
  exact oldOther051_first_cover order e.2 included

theorem fixedOriginalNineDisposition_369 : OriginalNineDispositionAt 369 := by
  intro r found
  have fixed : originalNineRows[369]? = some [384, 336, 480, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther052.length := by decide +kernel
  let e := oldOther052[0]'bound
  have included : e ∈ oldOther052 := List.getElem_mem (l := oldOther052) bound
  exact oldOther052_first_cover order e.2 included

theorem fixedOriginalNineDisposition_370 : OriginalNineDispositionAt 370 := by
  intro r found
  have fixed : originalNineRows[370]? = some [384, 352, 416, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_371 : OriginalNineDispositionAt 371 := by
  intro r found
  have fixed : originalNineRows[371]? = some [384, 352, 416, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_372 : OriginalNineDispositionAt 372 := by
  intro r found
  have fixed : originalNineRows[372]? = some [384, 352, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther052.length := by decide +kernel
  let e := oldOther052[1]'bound
  have included : e ∈ oldOther052 := List.getElem_mem (l := oldOther052) bound
  exact oldOther052_first_cover order e.2 included

theorem fixedOriginalNineDisposition_373 : OriginalNineDispositionAt 373 := by
  intro r found
  have fixed : originalNineRows[373]? = some [384, 384, 112, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_374 : OriginalNineDispositionAt 374 := by
  intro r found
  have fixed : originalNineRows[374]? = some [384, 384, 224, 352, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_375 : OriginalNineDispositionAt 375 := by
  intro r found
  have fixed : originalNineRows[375]? = some [384, 384, 224, 352, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_376 : OriginalNineDispositionAt 376 := by
  intro r found
  have fixed : originalNineRows[376]? = some [384, 384, 240, 368, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_377 : OriginalNineDispositionAt 377 := by
  intro r found
  have fixed : originalNineRows[377]? = some [384, 384, 352, 416, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_378 : OriginalNineDispositionAt 378 := by
  intro r found
  have fixed : originalNineRows[378]? = some [384, 384, 352, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_379 : OriginalNineDispositionAt 379 := by
  intro r found
  have fixed : originalNineRows[379]? = some [384, 384, 352, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_380 : OriginalNineDispositionAt 380 := by
  intro r found
  have fixed : originalNineRows[380]? = some [384, 384, 368, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_381 : OriginalNineDispositionAt 381 := by
  intro r found
  have fixed : originalNineRows[381]? = some [384, 384, 384, 224, 352, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_382 : OriginalNineDispositionAt 382 := by
  intro r found
  have fixed : originalNineRows[382]? = some [384, 384, 384, 352, 352, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_383 : OriginalNineDispositionAt 383 := by
  intro r found
  have fixed : originalNineRows[383]? = some [384, 384, 384, 352, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem originalNineDispositions_window015 (i : Nat) (inside : i ∈ List.range' 360 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 360 ∨ i = 361 ∨ i = 362 ∨ i = 363 ∨ i = 364 ∨ i = 365 ∨ i = 366 ∨ i = 367 ∨ i = 368 ∨ i = 369 ∨ i = 370 ∨ i = 371 ∨ i = 372 ∨ i = 373 ∨ i = 374 ∨ i = 375 ∨ i = 376 ∨ i = 377 ∨ i = 378 ∨ i = 379 ∨ i = 380 ∨ i = 381 ∨ i = 382 ∨ i = 383 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_360
  · exact fixedOriginalNineDisposition_361
  · exact fixedOriginalNineDisposition_362
  · exact fixedOriginalNineDisposition_363
  · exact fixedOriginalNineDisposition_364
  · exact fixedOriginalNineDisposition_365
  · exact fixedOriginalNineDisposition_366
  · exact fixedOriginalNineDisposition_367
  · exact fixedOriginalNineDisposition_368
  · exact fixedOriginalNineDisposition_369
  · exact fixedOriginalNineDisposition_370
  · exact fixedOriginalNineDisposition_371
  · exact fixedOriginalNineDisposition_372
  · exact fixedOriginalNineDisposition_373
  · exact fixedOriginalNineDisposition_374
  · exact fixedOriginalNineDisposition_375
  · exact fixedOriginalNineDisposition_376
  · exact fixedOriginalNineDisposition_377
  · exact fixedOriginalNineDisposition_378
  · exact fixedOriginalNineDisposition_379
  · exact fixedOriginalNineDisposition_380
  · exact fixedOriginalNineDisposition_381
  · exact fixedOriginalNineDisposition_382
  · exact fixedOriginalNineDisposition_383

#print axioms originalNineDispositions_window015

end FiniteTopology.R865SortedCorePrefix
