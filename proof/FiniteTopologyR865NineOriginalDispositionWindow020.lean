module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther078
public import FiniteTopologyR865NineOldTargetOther079
public import FiniteTopologyR865NineOldTargetOther080
public import FiniteTopologyR865NineOldTargetOther081
public import FiniteTopologyR865NineOldTargetOther082
public import FiniteTopologyR865NineOldTargetOther083
public import FiniteTopologyR865NineOldTargetDeletion002
public import FiniteTopologyR865NineOldTargetOther084

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_480 : OriginalNineDispositionAt 480 := by
  intro r found
  have fixed : originalNineRows[480]? = some [400, 464, 480, 480, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther078.length := by decide +kernel
  let e := oldOther078[1]'bound
  have included : e ∈ oldOther078 := List.getElem_mem (l := oldOther078) bound
  exact oldOther078_first_cover order e.2 included

theorem fixedOriginalNineDisposition_481 : OriginalNineDispositionAt 481 := by
  intro r found
  have fixed : originalNineRows[481]? = some [400, 464, 480, 480, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther079.length := by decide +kernel
  let e := oldOther079[0]'bound
  have included : e ∈ oldOther079 := List.getElem_mem (l := oldOther079) bound
  exact oldOther079_first_cover order e.2 included

theorem fixedOriginalNineDisposition_482 : OriginalNineDispositionAt 482 := by
  intro r found
  have fixed : originalNineRows[482]? = some [400, 464, 480, 480, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther079.length := by decide +kernel
  let e := oldOther079[1]'bound
  have included : e ∈ oldOther079 := List.getElem_mem (l := oldOther079) bound
  exact oldOther079_first_cover order e.2 included

theorem fixedOriginalNineDisposition_483 : OriginalNineDispositionAt 483 := by
  intro r found
  have fixed : originalNineRows[483]? = some [400, 480, 480, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_484 : OriginalNineDispositionAt 484 := by
  intro r found
  have fixed : originalNineRows[484]? = some [400, 480, 480, 496, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther080.length := by decide +kernel
  let e := oldOther080[0]'bound
  have included : e ∈ oldOther080 := List.getElem_mem (l := oldOther080) bound
  exact oldOther080_first_cover order e.2 included

theorem fixedOriginalNineDisposition_485 : OriginalNineDispositionAt 485 := by
  intro r found
  have fixed : originalNineRows[485]? = some [400, 480, 480, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther080.length := by decide +kernel
  let e := oldOther080[1]'bound
  have included : e ∈ oldOther080 := List.getElem_mem (l := oldOther080) bound
  exact oldOther080_first_cover order e.2 included

theorem fixedOriginalNineDisposition_486 : OriginalNineDispositionAt 486 := by
  intro r found
  have fixed : originalNineRows[486]? = some [400, 480, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_487 : OriginalNineDispositionAt 487 := by
  intro r found
  have fixed : originalNineRows[487]? = some [400, 480, 496, 496, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther081.length := by decide +kernel
  let e := oldOther081[0]'bound
  have included : e ∈ oldOther081 := List.getElem_mem (l := oldOther081) bound
  exact oldOther081_first_cover order e.2 included

theorem fixedOriginalNineDisposition_488 : OriginalNineDispositionAt 488 := by
  intro r found
  have fixed : originalNineRows[488]? = some [400, 480, 496, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther081.length := by decide +kernel
  let e := oldOther081[1]'bound
  have included : e ∈ oldOther081 := List.getElem_mem (l := oldOther081) bound
  exact oldOther081_first_cover order e.2 included

theorem fixedOriginalNineDisposition_489 : OriginalNineDispositionAt 489 := by
  intro r found
  have fixed : originalNineRows[489]? = some [408, 480, 504, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_490 : OriginalNineDispositionAt 490 := by
  intro r found
  have fixed : originalNineRows[490]? = some [408, 480, 504, 0, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther082.length := by decide +kernel
  let e := oldOther082[0]'bound
  have included : e ∈ oldOther082 := List.getElem_mem (l := oldOther082) bound
  exact oldOther082_first_cover order e.2 included

theorem fixedOriginalNineDisposition_491 : OriginalNineDispositionAt 491 := by
  intro r found
  have fixed : originalNineRows[491]? = some [408, 480, 504, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther082.length := by decide +kernel
  let e := oldOther082[1]'bound
  have included : e ∈ oldOther082 := List.getElem_mem (l := oldOther082) bound
  exact oldOther082_first_cover order e.2 included

theorem fixedOriginalNineDisposition_492 : OriginalNineDispositionAt 492 := by
  intro r found
  have fixed : originalNineRows[492]? = some [408, 480, 504, 0, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther083.length := by decide +kernel
  let e := oldOther083[0]'bound
  have included : e ∈ oldOther083 := List.getElem_mem (l := oldOther083) bound
  exact oldOther083_first_cover order e.2 included

theorem fixedOriginalNineDisposition_493 : OriginalNineDispositionAt 493 := by
  intro r found
  have fixed : originalNineRows[493]? = some [408, 480, 504, 384, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 3 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[3]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_494 : OriginalNineDispositionAt 494 := by
  intro r found
  have fixed : originalNineRows[494]? = some [408, 488, 496, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_495 : OriginalNineDispositionAt 495 := by
  intro r found
  have fixed : originalNineRows[495]? = some [408, 488, 496, 0, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther083.length := by decide +kernel
  let e := oldOther083[1]'bound
  have included : e ∈ oldOther083 := List.getElem_mem (l := oldOther083) bound
  exact oldOther083_first_cover order e.2 included

theorem fixedOriginalNineDisposition_496 : OriginalNineDispositionAt 496 := by
  intro r found
  have fixed : originalNineRows[496]? = some [408, 488, 496, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther084.length := by decide +kernel
  let e := oldOther084[0]'bound
  have included : e ∈ oldOther084 := List.getElem_mem (l := oldOther084) bound
  exact oldOther084_first_cover order e.2 included

theorem fixedOriginalNineDisposition_497 : OriginalNineDispositionAt 497 := by
  intro r found
  have fixed : originalNineRows[497]? = some [408, 488, 496, 0, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 4 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[4]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_498 : OriginalNineDispositionAt 498 := by
  intro r found
  have fixed : originalNineRows[498]? = some [408, 488, 496, 384, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 5 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[5]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_499 : OriginalNineDispositionAt 499 := by
  intro r found
  have fixed : originalNineRows[499]? = some [416, 416, 448, 448, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_500 : OriginalNineDispositionAt 500 := by
  intro r found
  have fixed : originalNineRows[500]? = some [416, 416, 448, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_501 : OriginalNineDispositionAt 501 := by
  intro r found
  have fixed : originalNineRows[501]? = some [416, 448, 448, 448, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_502 : OriginalNineDispositionAt 502 := by
  intro r found
  have fixed : originalNineRows[502]? = some [416, 448, 448, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_503 : OriginalNineDispositionAt 503 := by
  intro r found
  have fixed : originalNineRows[503]? = some [416, 448, 480, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem originalNineDispositions_window020 (i : Nat) (inside : i ∈ List.range' 480 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 480 ∨ i = 481 ∨ i = 482 ∨ i = 483 ∨ i = 484 ∨ i = 485 ∨ i = 486 ∨ i = 487 ∨ i = 488 ∨ i = 489 ∨ i = 490 ∨ i = 491 ∨ i = 492 ∨ i = 493 ∨ i = 494 ∨ i = 495 ∨ i = 496 ∨ i = 497 ∨ i = 498 ∨ i = 499 ∨ i = 500 ∨ i = 501 ∨ i = 502 ∨ i = 503 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_480
  · exact fixedOriginalNineDisposition_481
  · exact fixedOriginalNineDisposition_482
  · exact fixedOriginalNineDisposition_483
  · exact fixedOriginalNineDisposition_484
  · exact fixedOriginalNineDisposition_485
  · exact fixedOriginalNineDisposition_486
  · exact fixedOriginalNineDisposition_487
  · exact fixedOriginalNineDisposition_488
  · exact fixedOriginalNineDisposition_489
  · exact fixedOriginalNineDisposition_490
  · exact fixedOriginalNineDisposition_491
  · exact fixedOriginalNineDisposition_492
  · exact fixedOriginalNineDisposition_493
  · exact fixedOriginalNineDisposition_494
  · exact fixedOriginalNineDisposition_495
  · exact fixedOriginalNineDisposition_496
  · exact fixedOriginalNineDisposition_497
  · exact fixedOriginalNineDisposition_498
  · exact fixedOriginalNineDisposition_499
  · exact fixedOriginalNineDisposition_500
  · exact fixedOriginalNineDisposition_501
  · exact fixedOriginalNineDisposition_502
  · exact fixedOriginalNineDisposition_503

#print axioms originalNineDispositions_window020

end FiniteTopology.R865SortedCorePrefix
