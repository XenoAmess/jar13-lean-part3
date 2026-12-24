module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther057
public import FiniteTopologyR865NineOldTargetOther058
public import FiniteTopologyR865NineOldTargetDeletion001
public import FiniteTopologyR865NineOldTargetOther059
public import FiniteTopologyR865NineOldTargetOther060
public import FiniteTopologyR865NineOldTargetOther061
public import FiniteTopologyR865NineOldTargetOther062
public import FiniteTopologyR865NineOldTargetOther063

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_408 : OriginalNineDispositionAt 408 := by
  intro r found
  have fixed : originalNineRows[408]? = some [384, 400, 480, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther057.length := by decide +kernel
  let e := oldOther057[0]'bound
  have included : e ∈ oldOther057 := List.getElem_mem (l := oldOther057) bound
  exact oldOther057_first_cover order e.2 included

theorem fixedOriginalNineDisposition_409 : OriginalNineDispositionAt 409 := by
  intro r found
  have fixed : originalNineRows[409]? = some [384, 416, 416, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_410 : OriginalNineDispositionAt 410 := by
  intro r found
  have fixed : originalNineRows[410]? = some [384, 416, 448, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_411 : OriginalNineDispositionAt 411 := by
  intro r found
  have fixed : originalNineRows[411]? = some [384, 416, 448, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_412 : OriginalNineDispositionAt 412 := by
  intro r found
  have fixed : originalNineRows[412]? = some [384, 432, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_413 : OriginalNineDispositionAt 413 := by
  intro r found
  have fixed : originalNineRows[413]? = some [384, 432, 464, 480, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther057.length := by decide +kernel
  let e := oldOther057[1]'bound
  have included : e ∈ oldOther057 := List.getElem_mem (l := oldOther057) bound
  exact oldOther057_first_cover order e.2 included

theorem fixedOriginalNineDisposition_414 : OriginalNineDispositionAt 414 := by
  intro r found
  have fixed : originalNineRows[414]? = some [384, 432, 464, 480, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther058.length := by decide +kernel
  let e := oldOther058[0]'bound
  have included : e ∈ oldOther058 := List.getElem_mem (l := oldOther058) bound
  exact oldOther058_first_cover order e.2 included

theorem fixedOriginalNineDisposition_415 : OriginalNineDispositionAt 415 := by
  intro r found
  have fixed : originalNineRows[415]? = some [384, 432, 464, 480, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 12 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[12]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_416 : OriginalNineDispositionAt 416 := by
  intro r found
  have fixed : originalNineRows[416]? = some [384, 448, 448, 448, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_417 : OriginalNineDispositionAt 417 := by
  intro r found
  have fixed : originalNineRows[417]? = some [384, 448, 448, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_418 : OriginalNineDispositionAt 418 := by
  intro r found
  have fixed : originalNineRows[418]? = some [384, 448, 448, 480, 480, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther058.length := by decide +kernel
  let e := oldOther058[1]'bound
  have included : e ∈ oldOther058 := List.getElem_mem (l := oldOther058) bound
  exact oldOther058_first_cover order e.2 included

theorem fixedOriginalNineDisposition_419 : OriginalNineDispositionAt 419 := by
  intro r found
  have fixed : originalNineRows[419]? = some [384, 448, 480, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_420 : OriginalNineDispositionAt 420 := by
  intro r found
  have fixed : originalNineRows[420]? = some [384, 448, 480, 480, 480, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther059.length := by decide +kernel
  let e := oldOther059[0]'bound
  have included : e ∈ oldOther059 := List.getElem_mem (l := oldOther059) bound
  exact oldOther059_first_cover order e.2 included

theorem fixedOriginalNineDisposition_421 : OriginalNineDispositionAt 421 := by
  intro r found
  have fixed : originalNineRows[421]? = some [384, 448, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_422 : OriginalNineDispositionAt 422 := by
  intro r found
  have fixed : originalNineRows[422]? = some [384, 448, 496, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther059.length := by decide +kernel
  let e := oldOther059[1]'bound
  have included : e ∈ oldOther059 := List.getElem_mem (l := oldOther059) bound
  exact oldOther059_first_cover order e.2 included

theorem fixedOriginalNineDisposition_423 : OriginalNineDispositionAt 423 := by
  intro r found
  have fixed : originalNineRows[423]? = some [384, 448, 496, 496, 0, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther060.length := by decide +kernel
  let e := oldOther060[0]'bound
  have included : e ∈ oldOther060 := List.getElem_mem (l := oldOther060) bound
  exact oldOther060_first_cover order e.2 included

theorem fixedOriginalNineDisposition_424 : OriginalNineDispositionAt 424 := by
  intro r found
  have fixed : originalNineRows[424]? = some [384, 448, 496, 496, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther060.length := by decide +kernel
  let e := oldOther060[1]'bound
  have included : e ∈ oldOther060 := List.getElem_mem (l := oldOther060) bound
  exact oldOther060_first_cover order e.2 included

theorem fixedOriginalNineDisposition_425 : OriginalNineDispositionAt 425 := by
  intro r found
  have fixed : originalNineRows[425]? = some [384, 448, 496, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther061.length := by decide +kernel
  let e := oldOther061[0]'bound
  have included : e ∈ oldOther061 := List.getElem_mem (l := oldOther061) bound
  exact oldOther061_first_cover order e.2 included

theorem fixedOriginalNineDisposition_426 : OriginalNineDispositionAt 426 := by
  intro r found
  have fixed : originalNineRows[426]? = some [384, 448, 496, 496, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther061.length := by decide +kernel
  let e := oldOther061[1]'bound
  have included : e ∈ oldOther061 := List.getElem_mem (l := oldOther061) bound
  exact oldOther061_first_cover order e.2 included

theorem fixedOriginalNineDisposition_427 : OriginalNineDispositionAt 427 := by
  intro r found
  have fixed : originalNineRows[427]? = some [384, 448, 496, 496, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther062.length := by decide +kernel
  let e := oldOther062[0]'bound
  have included : e ∈ oldOther062 := List.getElem_mem (l := oldOther062) bound
  exact oldOther062_first_cover order e.2 included

theorem fixedOriginalNineDisposition_428 : OriginalNineDispositionAt 428 := by
  intro r found
  have fixed : originalNineRows[428]? = some [384, 464, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_429 : OriginalNineDispositionAt 429 := by
  intro r found
  have fixed : originalNineRows[429]? = some [384, 464, 480, 496, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther062.length := by decide +kernel
  let e := oldOther062[1]'bound
  have included : e ∈ oldOther062 := List.getElem_mem (l := oldOther062) bound
  exact oldOther062_first_cover order e.2 included

theorem fixedOriginalNineDisposition_430 : OriginalNineDispositionAt 430 := by
  intro r found
  have fixed : originalNineRows[430]? = some [384, 464, 480, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther063.length := by decide +kernel
  let e := oldOther063[0]'bound
  have included : e ∈ oldOther063 := List.getElem_mem (l := oldOther063) bound
  exact oldOther063_first_cover order e.2 included

theorem fixedOriginalNineDisposition_431 : OriginalNineDispositionAt 431 := by
  intro r found
  have fixed : originalNineRows[431]? = some [384, 464, 480, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther063.length := by decide +kernel
  let e := oldOther063[1]'bound
  have included : e ∈ oldOther063 := List.getElem_mem (l := oldOther063) bound
  exact oldOther063_first_cover order e.2 included

theorem originalNineDispositions_window017 (i : Nat) (inside : i ∈ List.range' 408 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 408 ∨ i = 409 ∨ i = 410 ∨ i = 411 ∨ i = 412 ∨ i = 413 ∨ i = 414 ∨ i = 415 ∨ i = 416 ∨ i = 417 ∨ i = 418 ∨ i = 419 ∨ i = 420 ∨ i = 421 ∨ i = 422 ∨ i = 423 ∨ i = 424 ∨ i = 425 ∨ i = 426 ∨ i = 427 ∨ i = 428 ∨ i = 429 ∨ i = 430 ∨ i = 431 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_408
  · exact fixedOriginalNineDisposition_409
  · exact fixedOriginalNineDisposition_410
  · exact fixedOriginalNineDisposition_411
  · exact fixedOriginalNineDisposition_412
  · exact fixedOriginalNineDisposition_413
  · exact fixedOriginalNineDisposition_414
  · exact fixedOriginalNineDisposition_415
  · exact fixedOriginalNineDisposition_416
  · exact fixedOriginalNineDisposition_417
  · exact fixedOriginalNineDisposition_418
  · exact fixedOriginalNineDisposition_419
  · exact fixedOriginalNineDisposition_420
  · exact fixedOriginalNineDisposition_421
  · exact fixedOriginalNineDisposition_422
  · exact fixedOriginalNineDisposition_423
  · exact fixedOriginalNineDisposition_424
  · exact fixedOriginalNineDisposition_425
  · exact fixedOriginalNineDisposition_426
  · exact fixedOriginalNineDisposition_427
  · exact fixedOriginalNineDisposition_428
  · exact fixedOriginalNineDisposition_429
  · exact fixedOriginalNineDisposition_430
  · exact fixedOriginalNineDisposition_431

#print axioms originalNineDispositions_window017

end FiniteTopology.R865SortedCorePrefix
