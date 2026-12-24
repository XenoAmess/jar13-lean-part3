module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther099
public import FiniteTopologyR865NineOldTargetOther100
public import FiniteTopologyR865NineOldTargetOther101
public import FiniteTopologyR865NineOldTargetOther102
public import FiniteTopologyR865NineOldTargetOther103
public import FiniteTopologyR865NineOldTargetDeletion002
public import FiniteTopologyR865NineOldTargetOther104
public import FiniteTopologyR865NineOldTargetPilotChart1
public import FiniteTopologyR865NineOldTargetOther105
public import FiniteTopologyR865NineOldTargetOther106
public import FiniteTopologyR865NineOldTargetOther107
public import FiniteTopologyR865NineOldTargetOther108

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_552 : OriginalNineDispositionAt 552 := by
  intro r found
  have fixed : originalNineRows[552]? = some [448, 480, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_553 : OriginalNineDispositionAt 553 := by
  intro r found
  have fixed : originalNineRows[553]? = some [448, 480, 496, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther099.length := by decide +kernel
  let e := oldOther099[1]'bound
  have included : e ∈ oldOther099 := List.getElem_mem (l := oldOther099) bound
  exact oldOther099_first_cover order e.2 included

theorem fixedOriginalNineDisposition_554 : OriginalNineDispositionAt 554 := by
  intro r found
  have fixed : originalNineRows[554]? = some [448, 480, 496, 496, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther100.length := by decide +kernel
  let e := oldOther100[0]'bound
  have included : e ∈ oldOther100 := List.getElem_mem (l := oldOther100) bound
  exact oldOther100_first_cover order e.2 included

theorem fixedOriginalNineDisposition_555 : OriginalNineDispositionAt 555 := by
  intro r found
  have fixed : originalNineRows[555]? = some [448, 480, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther100.length := by decide +kernel
  let e := oldOther100[1]'bound
  have included : e ∈ oldOther100 := List.getElem_mem (l := oldOther100) bound
  exact oldOther100_first_cover order e.2 included

theorem fixedOriginalNineDisposition_556 : OriginalNineDispositionAt 556 := by
  intro r found
  have fixed : originalNineRows[556]? = some [448, 480, 496, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther101.length := by decide +kernel
  let e := oldOther101[0]'bound
  have included : e ∈ oldOther101 := List.getElem_mem (l := oldOther101) bound
  exact oldOther101_first_cover order e.2 included

theorem fixedOriginalNineDisposition_557 : OriginalNineDispositionAt 557 := by
  intro r found
  have fixed : originalNineRows[557]? = some [448, 480, 496, 496, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther101.length := by decide +kernel
  let e := oldOther101[1]'bound
  have included : e ∈ oldOther101 := List.getElem_mem (l := oldOther101) bound
  exact oldOther101_first_cover order e.2 included

theorem fixedOriginalNineDisposition_558 : OriginalNineDispositionAt 558 := by
  intro r found
  have fixed : originalNineRows[558]? = some [448, 480, 496, 496, 448, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther102.length := by decide +kernel
  let e := oldOther102[0]'bound
  have included : e ∈ oldOther102 := List.getElem_mem (l := oldOther102) bound
  exact oldOther102_first_cover order e.2 included

theorem fixedOriginalNineDisposition_559 : OriginalNineDispositionAt 559 := by
  intro r found
  have fixed : originalNineRows[559]? = some [448, 496, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_560 : OriginalNineDispositionAt 560 := by
  intro r found
  have fixed : originalNineRows[560]? = some [448, 496, 496, 496, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther102.length := by decide +kernel
  let e := oldOther102[1]'bound
  have included : e ∈ oldOther102 := List.getElem_mem (l := oldOther102) bound
  exact oldOther102_first_cover order e.2 included

theorem fixedOriginalNineDisposition_561 : OriginalNineDispositionAt 561 := by
  intro r found
  have fixed : originalNineRows[561]? = some [448, 496, 496, 496, 0, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther103.length := by decide +kernel
  let e := oldOther103[0]'bound
  have included : e ∈ oldOther103 := List.getElem_mem (l := oldOther103) bound
  exact oldOther103_first_cover order e.2 included

theorem fixedOriginalNineDisposition_562 : OriginalNineDispositionAt 562 := by
  intro r found
  have fixed : originalNineRows[562]? = some [448, 496, 496, 496, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 11 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[11]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_563 : OriginalNineDispositionAt 563 := by
  intro r found
  have fixed : originalNineRows[563]? = some [448, 496, 496, 496, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther103.length := by decide +kernel
  let e := oldOther103[1]'bound
  have included : e ∈ oldOther103 := List.getElem_mem (l := oldOther103) bound
  exact oldOther103_first_cover order e.2 included

theorem fixedOriginalNineDisposition_564 : OriginalNineDispositionAt 564 := by
  intro r found
  have fixed : originalNineRows[564]? = some [448, 496, 496, 496, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther104.length := by decide +kernel
  let e := oldOther104[0]'bound
  have included : e ∈ oldOther104 := List.getElem_mem (l := oldOther104) bound
  exact oldOther104_first_cover order e.2 included

theorem fixedOriginalNineDisposition_565 : OriginalNineDispositionAt 565 := by
  intro r found
  have fixed : originalNineRows[565]? = some [448, 496, 496, 496, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldPilotChart1.length := by decide +kernel
  let e := oldPilotChart1[0]'bound
  have included : e ∈ oldPilotChart1 := List.getElem_mem (l := oldPilotChart1) bound
  exact oldPilotChart1_first_cover order e.2 included

theorem fixedOriginalNineDisposition_566 : OriginalNineDispositionAt 566 := by
  intro r found
  have fixed : originalNineRows[566]? = some [448, 504, 504, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_567 : OriginalNineDispositionAt 567 := by
  intro r found
  have fixed : originalNineRows[567]? = some [448, 504, 504, 0, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther104.length := by decide +kernel
  let e := oldOther104[1]'bound
  have included : e ∈ oldOther104 := List.getElem_mem (l := oldOther104) bound
  exact oldOther104_first_cover order e.2 included

theorem fixedOriginalNineDisposition_568 : OriginalNineDispositionAt 568 := by
  intro r found
  have fixed : originalNineRows[568]? = some [448, 504, 504, 0, 0, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther105.length := by decide +kernel
  let e := oldOther105[0]'bound
  have included : e ∈ oldOther105 := List.getElem_mem (l := oldOther105) bound
  exact oldOther105_first_cover order e.2 included

theorem fixedOriginalNineDisposition_569 : OriginalNineDispositionAt 569 := by
  intro r found
  have fixed : originalNineRows[569]? = some [448, 504, 504, 0, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther105.length := by decide +kernel
  let e := oldOther105[1]'bound
  have included : e ∈ oldOther105 := List.getElem_mem (l := oldOther105) bound
  exact oldOther105_first_cover order e.2 included

theorem fixedOriginalNineDisposition_570 : OriginalNineDispositionAt 570 := by
  intro r found
  have fixed : originalNineRows[570]? = some [448, 504, 504, 0, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther106.length := by decide +kernel
  let e := oldOther106[0]'bound
  have included : e ∈ oldOther106 := List.getElem_mem (l := oldOther106) bound
  exact oldOther106_first_cover order e.2 included

theorem fixedOriginalNineDisposition_571 : OriginalNineDispositionAt 571 := by
  intro r found
  have fixed : originalNineRows[571]? = some [448, 504, 504, 0, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther106.length := by decide +kernel
  let e := oldOther106[1]'bound
  have included : e ∈ oldOther106 := List.getElem_mem (l := oldOther106) bound
  exact oldOther106_first_cover order e.2 included

theorem fixedOriginalNineDisposition_572 : OriginalNineDispositionAt 572 := by
  intro r found
  have fixed : originalNineRows[572]? = some [448, 504, 504, 0, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther107.length := by decide +kernel
  let e := oldOther107[0]'bound
  have included : e ∈ oldOther107 := List.getElem_mem (l := oldOther107) bound
  exact oldOther107_first_cover order e.2 included

theorem fixedOriginalNineDisposition_573 : OriginalNineDispositionAt 573 := by
  intro r found
  have fixed : originalNineRows[573]? = some [448, 504, 504, 192, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther107.length := by decide +kernel
  let e := oldOther107[1]'bound
  have included : e ∈ oldOther107 := List.getElem_mem (l := oldOther107) bound
  exact oldOther107_first_cover order e.2 included

theorem fixedOriginalNineDisposition_574 : OriginalNineDispositionAt 574 := by
  intro r found
  have fixed : originalNineRows[574]? = some [448, 504, 504, 320, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther108.length := by decide +kernel
  let e := oldOther108[0]'bound
  have included : e ∈ oldOther108 := List.getElem_mem (l := oldOther108) bound
  exact oldOther108_first_cover order e.2 included

theorem fixedOriginalNineDisposition_575 : OriginalNineDispositionAt 575 := by
  intro r found
  have fixed : originalNineRows[575]? = some [448, 504, 504, 320, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther108.length := by decide +kernel
  let e := oldOther108[1]'bound
  have included : e ∈ oldOther108 := List.getElem_mem (l := oldOther108) bound
  exact oldOther108_first_cover order e.2 included

theorem originalNineDispositions_window023 (i : Nat) (inside : i ∈ List.range' 552 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 552 ∨ i = 553 ∨ i = 554 ∨ i = 555 ∨ i = 556 ∨ i = 557 ∨ i = 558 ∨ i = 559 ∨ i = 560 ∨ i = 561 ∨ i = 562 ∨ i = 563 ∨ i = 564 ∨ i = 565 ∨ i = 566 ∨ i = 567 ∨ i = 568 ∨ i = 569 ∨ i = 570 ∨ i = 571 ∨ i = 572 ∨ i = 573 ∨ i = 574 ∨ i = 575 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_552
  · exact fixedOriginalNineDisposition_553
  · exact fixedOriginalNineDisposition_554
  · exact fixedOriginalNineDisposition_555
  · exact fixedOriginalNineDisposition_556
  · exact fixedOriginalNineDisposition_557
  · exact fixedOriginalNineDisposition_558
  · exact fixedOriginalNineDisposition_559
  · exact fixedOriginalNineDisposition_560
  · exact fixedOriginalNineDisposition_561
  · exact fixedOriginalNineDisposition_562
  · exact fixedOriginalNineDisposition_563
  · exact fixedOriginalNineDisposition_564
  · exact fixedOriginalNineDisposition_565
  · exact fixedOriginalNineDisposition_566
  · exact fixedOriginalNineDisposition_567
  · exact fixedOriginalNineDisposition_568
  · exact fixedOriginalNineDisposition_569
  · exact fixedOriginalNineDisposition_570
  · exact fixedOriginalNineDisposition_571
  · exact fixedOriginalNineDisposition_572
  · exact fixedOriginalNineDisposition_573
  · exact fixedOriginalNineDisposition_574
  · exact fixedOriginalNineDisposition_575

#print axioms originalNineDispositions_window023

end FiniteTopology.R865SortedCorePrefix
