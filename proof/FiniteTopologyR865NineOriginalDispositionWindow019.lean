module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther072
public import FiniteTopologyR865NineOldTargetDeletion001
public import FiniteTopologyR865NineOldTargetDeletion002
public import FiniteTopologyR865NineOldTargetOther073
public import FiniteTopologyR865NineOldTargetOther074
public import FiniteTopologyR865NineOldTargetOther075
public import FiniteTopologyR865NineOldTargetOther076
public import FiniteTopologyR865NineOldTargetOther077
public import FiniteTopologyR865NineOldTargetOther078

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_456 : OriginalNineDispositionAt 456 := by
  intro r found
  have fixed : originalNineRows[456]? = some [384, 504, 504, 0, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther072.length := by decide +kernel
  let e := oldOther072[0]'bound
  have included : e ∈ oldOther072 := List.getElem_mem (l := oldOther072) bound
  exact oldOther072_first_cover order e.2 included

theorem fixedOriginalNineDisposition_457 : OriginalNineDispositionAt 457 := by
  intro r found
  have fixed : originalNineRows[457]? = some [384, 504, 504, 192, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 17 < oldDeletion001.length := by decide +kernel
  let e := oldDeletion001[17]'bound
  have included : e ∈ oldDeletion001 := List.getElem_mem (l := oldDeletion001) bound
  exact oldDeletion001_first_cover order e.2 included

theorem fixedOriginalNineDisposition_458 : OriginalNineDispositionAt 458 := by
  intro r found
  have fixed : originalNineRows[458]? = some [384, 504, 504, 320, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[0]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_459 : OriginalNineDispositionAt 459 := by
  intro r found
  have fixed : originalNineRows[459]? = some [384, 504, 504, 384, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[1]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_460 : OriginalNineDispositionAt 460 := by
  intro r found
  have fixed : originalNineRows[460]? = some [384, 504, 504, 384, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther072.length := by decide +kernel
  let e := oldOther072[1]'bound
  have included : e ∈ oldOther072 := List.getElem_mem (l := oldOther072) bound
  exact oldOther072_first_cover order e.2 included

theorem fixedOriginalNineDisposition_461 : OriginalNineDispositionAt 461 := by
  intro r found
  have fixed : originalNineRows[461]? = some [384, 504, 504, 448, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther073.length := by decide +kernel
  let e := oldOther073[0]'bound
  have included : e ∈ oldOther073 := List.getElem_mem (l := oldOther073) bound
  exact oldOther073_first_cover order e.2 included

theorem fixedOriginalNineDisposition_462 : OriginalNineDispositionAt 462 := by
  intro r found
  have fixed : originalNineRows[462]? = some [384, 504, 504, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther073.length := by decide +kernel
  let e := oldOther073[1]'bound
  have included : e ∈ oldOther073 := List.getElem_mem (l := oldOther073) bound
  exact oldOther073_first_cover order e.2 included

theorem fixedOriginalNineDisposition_463 : OriginalNineDispositionAt 463 := by
  intro r found
  have fixed : originalNineRows[463]? = some [384, 504, 504, 480, 480, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther074.length := by decide +kernel
  let e := oldOther074[0]'bound
  have included : e ∈ oldOther074 := List.getElem_mem (l := oldOther074) bound
  exact oldOther074_first_cover order e.2 included

theorem fixedOriginalNineDisposition_464 : OriginalNineDispositionAt 464 := by
  intro r found
  have fixed : originalNineRows[464]? = some [384, 504, 504, 480, 480, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 2 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[2]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_465 : OriginalNineDispositionAt 465 := by
  intro r found
  have fixed : originalNineRows[465]? = some [392, 496, 504, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_466 : OriginalNineDispositionAt 466 := by
  intro r found
  have fixed : originalNineRows[466]? = some [392, 496, 504, 0, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther074.length := by decide +kernel
  let e := oldOther074[1]'bound
  have included : e ∈ oldOther074 := List.getElem_mem (l := oldOther074) bound
  exact oldOther074_first_cover order e.2 included

theorem fixedOriginalNineDisposition_467 : OriginalNineDispositionAt 467 := by
  intro r found
  have fixed : originalNineRows[467]? = some [392, 496, 504, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther075.length := by decide +kernel
  let e := oldOther075[0]'bound
  have included : e ∈ oldOther075 := List.getElem_mem (l := oldOther075) bound
  exact oldOther075_first_cover order e.2 included

theorem fixedOriginalNineDisposition_468 : OriginalNineDispositionAt 468 := by
  intro r found
  have fixed : originalNineRows[468]? = some [392, 496, 504, 0, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther075.length := by decide +kernel
  let e := oldOther075[1]'bound
  have included : e ∈ oldOther075 := List.getElem_mem (l := oldOther075) bound
  exact oldOther075_first_cover order e.2 included

theorem fixedOriginalNineDisposition_469 : OriginalNineDispositionAt 469 := by
  intro r found
  have fixed : originalNineRows[469]? = some [392, 496, 504, 0, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther076.length := by decide +kernel
  let e := oldOther076[0]'bound
  have included : e ∈ oldOther076 := List.getElem_mem (l := oldOther076) bound
  exact oldOther076_first_cover order e.2 included

theorem fixedOriginalNineDisposition_470 : OriginalNineDispositionAt 470 := by
  intro r found
  have fixed : originalNineRows[470]? = some [400, 400, 480, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_471 : OriginalNineDispositionAt 471 := by
  intro r found
  have fixed : originalNineRows[471]? = some [400, 400, 480, 480, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther076.length := by decide +kernel
  let e := oldOther076[1]'bound
  have included : e ∈ oldOther076 := List.getElem_mem (l := oldOther076) bound
  exact oldOther076_first_cover order e.2 included

theorem fixedOriginalNineDisposition_472 : OriginalNineDispositionAt 472 := by
  intro r found
  have fixed : originalNineRows[472]? = some [400, 400, 480, 480, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther077.length := by decide +kernel
  let e := oldOther077[0]'bound
  have included : e ∈ oldOther077 := List.getElem_mem (l := oldOther077) bound
  exact oldOther077_first_cover order e.2 included

theorem fixedOriginalNineDisposition_473 : OriginalNineDispositionAt 473 := by
  intro r found
  have fixed : originalNineRows[473]? = some [400, 416, 448, 368, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_474 : OriginalNineDispositionAt 474 := by
  intro r found
  have fixed : originalNineRows[474]? = some [400, 416, 448, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_475 : OriginalNineDispositionAt 475 := by
  intro r found
  have fixed : originalNineRows[475]? = some [400, 416, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_476 : OriginalNineDispositionAt 476 := by
  intro r found
  have fixed : originalNineRows[476]? = some [400, 416, 464, 480, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther077.length := by decide +kernel
  let e := oldOther077[1]'bound
  have included : e ∈ oldOther077 := List.getElem_mem (l := oldOther077) bound
  exact oldOther077_first_cover order e.2 included

theorem fixedOriginalNineDisposition_477 : OriginalNineDispositionAt 477 := by
  intro r found
  have fixed : originalNineRows[477]? = some [400, 448, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_478 : OriginalNineDispositionAt 478 := by
  intro r found
  have fixed : originalNineRows[478]? = some [400, 448, 480, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther078.length := by decide +kernel
  let e := oldOther078[0]'bound
  have included : e ∈ oldOther078 := List.getElem_mem (l := oldOther078) bound
  exact oldOther078_first_cover order e.2 included

theorem fixedOriginalNineDisposition_479 : OriginalNineDispositionAt 479 := by
  intro r found
  have fixed : originalNineRows[479]? = some [400, 464, 480, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem originalNineDispositions_window019 (i : Nat) (inside : i ∈ List.range' 456 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 456 ∨ i = 457 ∨ i = 458 ∨ i = 459 ∨ i = 460 ∨ i = 461 ∨ i = 462 ∨ i = 463 ∨ i = 464 ∨ i = 465 ∨ i = 466 ∨ i = 467 ∨ i = 468 ∨ i = 469 ∨ i = 470 ∨ i = 471 ∨ i = 472 ∨ i = 473 ∨ i = 474 ∨ i = 475 ∨ i = 476 ∨ i = 477 ∨ i = 478 ∨ i = 479 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_456
  · exact fixedOriginalNineDisposition_457
  · exact fixedOriginalNineDisposition_458
  · exact fixedOriginalNineDisposition_459
  · exact fixedOriginalNineDisposition_460
  · exact fixedOriginalNineDisposition_461
  · exact fixedOriginalNineDisposition_462
  · exact fixedOriginalNineDisposition_463
  · exact fixedOriginalNineDisposition_464
  · exact fixedOriginalNineDisposition_465
  · exact fixedOriginalNineDisposition_466
  · exact fixedOriginalNineDisposition_467
  · exact fixedOriginalNineDisposition_468
  · exact fixedOriginalNineDisposition_469
  · exact fixedOriginalNineDisposition_470
  · exact fixedOriginalNineDisposition_471
  · exact fixedOriginalNineDisposition_472
  · exact fixedOriginalNineDisposition_473
  · exact fixedOriginalNineDisposition_474
  · exact fixedOriginalNineDisposition_475
  · exact fixedOriginalNineDisposition_476
  · exact fixedOriginalNineDisposition_477
  · exact fixedOriginalNineDisposition_478
  · exact fixedOriginalNineDisposition_479

#print axioms originalNineDispositions_window019

end FiniteTopology.R865SortedCorePrefix
