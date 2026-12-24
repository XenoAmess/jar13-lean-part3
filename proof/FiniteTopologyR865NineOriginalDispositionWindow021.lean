module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther084
public import FiniteTopologyR865NineOldTargetOther085
public import FiniteTopologyR865NineOldTargetOther086
public import FiniteTopologyR865NineOldTargetOther087
public import FiniteTopologyR865NineOldTargetOther088
public import FiniteTopologyR865NineOldTargetDeletion002
public import FiniteTopologyR865NineOldTargetOther089
public import FiniteTopologyR865NineOldTargetOther090
public import FiniteTopologyR865NineOldTargetOther091

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_504 : OriginalNineDispositionAt 504 := by
  intro r found
  have fixed : originalNineRows[504]? = some [416, 448, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_505 : OriginalNineDispositionAt 505 := by
  intro r found
  have fixed : originalNineRows[505]? = some [416, 448, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther084.length := by decide +kernel
  let e := oldOther084[1]'bound
  have included : e ∈ oldOther084 := List.getElem_mem (l := oldOther084) bound
  exact oldOther084_first_cover order e.2 included

theorem fixedOriginalNineDisposition_506 : OriginalNineDispositionAt 506 := by
  intro r found
  have fixed : originalNineRows[506]? = some [416, 448, 496, 496, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther085.length := by decide +kernel
  let e := oldOther085[0]'bound
  have included : e ∈ oldOther085 := List.getElem_mem (l := oldOther085) bound
  exact oldOther085_first_cover order e.2 included

theorem fixedOriginalNineDisposition_507 : OriginalNineDispositionAt 507 := by
  intro r found
  have fixed : originalNineRows[507]? = some [416, 464, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_508 : OriginalNineDispositionAt 508 := by
  intro r found
  have fixed : originalNineRows[508]? = some [416, 464, 480, 496, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther085.length := by decide +kernel
  let e := oldOther085[1]'bound
  have included : e ∈ oldOther085 := List.getElem_mem (l := oldOther085) bound
  exact oldOther085_first_cover order e.2 included

theorem fixedOriginalNineDisposition_509 : OriginalNineDispositionAt 509 := by
  intro r found
  have fixed : originalNineRows[509]? = some [416, 464, 480, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther086.length := by decide +kernel
  let e := oldOther086[0]'bound
  have included : e ∈ oldOther086 := List.getElem_mem (l := oldOther086) bound
  exact oldOther086_first_cover order e.2 included

theorem fixedOriginalNineDisposition_510 : OriginalNineDispositionAt 510 := by
  intro r found
  have fixed : originalNineRows[510]? = some [416, 464, 480, 496, 384, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther086.length := by decide +kernel
  let e := oldOther086[1]'bound
  have included : e ∈ oldOther086 := List.getElem_mem (l := oldOther086) bound
  exact oldOther086_first_cover order e.2 included

theorem fixedOriginalNineDisposition_511 : OriginalNineDispositionAt 511 := by
  intro r found
  have fixed : originalNineRows[511]? = some [416, 480, 496, 496, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther087.length := by decide +kernel
  let e := oldOther087[0]'bound
  have included : e ∈ oldOther087 := List.getElem_mem (l := oldOther087) bound
  exact oldOther087_first_cover order e.2 included

theorem fixedOriginalNineDisposition_512 : OriginalNineDispositionAt 512 := by
  intro r found
  have fixed : originalNineRows[512]? = some [416, 504, 504, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther087.length := by decide +kernel
  let e := oldOther087[1]'bound
  have included : e ∈ oldOther087 := List.getElem_mem (l := oldOther087) bound
  exact oldOther087_first_cover order e.2 included

theorem fixedOriginalNineDisposition_513 : OriginalNineDispositionAt 513 := by
  intro r found
  have fixed : originalNineRows[513]? = some [416, 504, 504, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther088.length := by decide +kernel
  let e := oldOther088[0]'bound
  have included : e ∈ oldOther088 := List.getElem_mem (l := oldOther088) bound
  exact oldOther088_first_cover order e.2 included

theorem fixedOriginalNineDisposition_514 : OriginalNineDispositionAt 514 := by
  intro r found
  have fixed : originalNineRows[514]? = some [424, 464, 504, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther088.length := by decide +kernel
  let e := oldOther088[1]'bound
  have included : e ∈ oldOther088 := List.getElem_mem (l := oldOther088) bound
  exact oldOther088_first_cover order e.2 included

theorem fixedOriginalNineDisposition_515 : OriginalNineDispositionAt 515 := by
  intro r found
  have fixed : originalNineRows[515]? = some [424, 472, 496, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 6 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[6]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_516 : OriginalNineDispositionAt 516 := by
  intro r found
  have fixed : originalNineRows[516]? = some [432, 464, 480, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_517 : OriginalNineDispositionAt 517 := by
  intro r found
  have fixed : originalNineRows[517]? = some [432, 464, 480, 480, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther089.length := by decide +kernel
  let e := oldOther089[0]'bound
  have included : e ∈ oldOther089 := List.getElem_mem (l := oldOther089) bound
  exact oldOther089_first_cover order e.2 included

theorem fixedOriginalNineDisposition_518 : OriginalNineDispositionAt 518 := by
  intro r found
  have fixed : originalNineRows[518]? = some [432, 464, 480, 480, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther089.length := by decide +kernel
  let e := oldOther089[1]'bound
  have included : e ∈ oldOther089 := List.getElem_mem (l := oldOther089) bound
  exact oldOther089_first_cover order e.2 included

theorem fixedOriginalNineDisposition_519 : OriginalNineDispositionAt 519 := by
  intro r found
  have fixed : originalNineRows[519]? = some [432, 464, 480, 480, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther090.length := by decide +kernel
  let e := oldOther090[0]'bound
  have included : e ∈ oldOther090 := List.getElem_mem (l := oldOther090) bound
  exact oldOther090_first_cover order e.2 included

theorem fixedOriginalNineDisposition_520 : OriginalNineDispositionAt 520 := by
  intro r found
  have fixed : originalNineRows[520]? = some [432, 464, 480, 480, 384, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 7 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[7]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_521 : OriginalNineDispositionAt 521 := by
  intro r found
  have fixed : originalNineRows[521]? = some [432, 464, 480, 480, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 8 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[8]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_522 : OriginalNineDispositionAt 522 := by
  intro r found
  have fixed : originalNineRows[522]? = some [432, 464, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_523 : OriginalNineDispositionAt 523 := by
  intro r found
  have fixed : originalNineRows[523]? = some [432, 464, 480, 496, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther090.length := by decide +kernel
  let e := oldOther090[1]'bound
  have included : e ∈ oldOther090 := List.getElem_mem (l := oldOther090) bound
  exact oldOther090_first_cover order e.2 included

theorem fixedOriginalNineDisposition_524 : OriginalNineDispositionAt 524 := by
  intro r found
  have fixed : originalNineRows[524]? = some [432, 464, 480, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther091.length := by decide +kernel
  let e := oldOther091[0]'bound
  have included : e ∈ oldOther091 := List.getElem_mem (l := oldOther091) bound
  exact oldOther091_first_cover order e.2 included

theorem fixedOriginalNineDisposition_525 : OriginalNineDispositionAt 525 := by
  intro r found
  have fixed : originalNineRows[525]? = some [432, 464, 480, 496, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 9 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[9]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_526 : OriginalNineDispositionAt 526 := by
  intro r found
  have fixed : originalNineRows[526]? = some [432, 472, 488, 0, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 10 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[10]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_527 : OriginalNineDispositionAt 527 := by
  intro r found
  have fixed : originalNineRows[527]? = some [448, 432, 464, 480, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem originalNineDispositions_window021 (i : Nat) (inside : i ∈ List.range' 504 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 504 ∨ i = 505 ∨ i = 506 ∨ i = 507 ∨ i = 508 ∨ i = 509 ∨ i = 510 ∨ i = 511 ∨ i = 512 ∨ i = 513 ∨ i = 514 ∨ i = 515 ∨ i = 516 ∨ i = 517 ∨ i = 518 ∨ i = 519 ∨ i = 520 ∨ i = 521 ∨ i = 522 ∨ i = 523 ∨ i = 524 ∨ i = 525 ∨ i = 526 ∨ i = 527 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_504
  · exact fixedOriginalNineDisposition_505
  · exact fixedOriginalNineDisposition_506
  · exact fixedOriginalNineDisposition_507
  · exact fixedOriginalNineDisposition_508
  · exact fixedOriginalNineDisposition_509
  · exact fixedOriginalNineDisposition_510
  · exact fixedOriginalNineDisposition_511
  · exact fixedOriginalNineDisposition_512
  · exact fixedOriginalNineDisposition_513
  · exact fixedOriginalNineDisposition_514
  · exact fixedOriginalNineDisposition_515
  · exact fixedOriginalNineDisposition_516
  · exact fixedOriginalNineDisposition_517
  · exact fixedOriginalNineDisposition_518
  · exact fixedOriginalNineDisposition_519
  · exact fixedOriginalNineDisposition_520
  · exact fixedOriginalNineDisposition_521
  · exact fixedOriginalNineDisposition_522
  · exact fixedOriginalNineDisposition_523
  · exact fixedOriginalNineDisposition_524
  · exact fixedOriginalNineDisposition_525
  · exact fixedOriginalNineDisposition_526
  · exact fixedOriginalNineDisposition_527

#print axioms originalNineDispositions_window021

end FiniteTopology.R865SortedCorePrefix
