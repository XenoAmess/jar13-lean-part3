module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther109
public import FiniteTopologyR865NineOldTargetOther110
public import FiniteTopologyR865NineOldTargetOther111
public import FiniteTopologyR865NineOldTargetOther112
public import FiniteTopologyR865NineOldTargetDeletion002
public import FiniteTopologyR865NineOldTargetOther113
public import FiniteTopologyR865NineOldTargetOther114
public import FiniteTopologyR865NineOldTargetOther115
public import FiniteTopologyR865NineOldTargetDeletion003
public import FiniteTopologyR865NineOldTargetOther116

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_576 : OriginalNineDispositionAt 576 := by
  intro r found
  have fixed : originalNineRows[576]? = some [448, 504, 504, 384, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther109.length := by decide +kernel
  let e := oldOther109[0]'bound
  have included : e ∈ oldOther109 := List.getElem_mem (l := oldOther109) bound
  exact oldOther109_first_cover order e.2 included

theorem fixedOriginalNineDisposition_577 : OriginalNineDispositionAt 577 := by
  intro r found
  have fixed : originalNineRows[577]? = some [448, 504, 504, 384, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther109.length := by decide +kernel
  let e := oldOther109[1]'bound
  have included : e ∈ oldOther109 := List.getElem_mem (l := oldOther109) bound
  exact oldOther109_first_cover order e.2 included

theorem fixedOriginalNineDisposition_578 : OriginalNineDispositionAt 578 := by
  intro r found
  have fixed : originalNineRows[578]? = some [448, 504, 504, 384, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther110.length := by decide +kernel
  let e := oldOther110[0]'bound
  have included : e ∈ oldOther110 := List.getElem_mem (l := oldOther110) bound
  exact oldOther110_first_cover order e.2 included

theorem fixedOriginalNineDisposition_579 : OriginalNineDispositionAt 579 := by
  intro r found
  have fixed : originalNineRows[579]? = some [448, 504, 504, 448, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther111.length := by decide +kernel
  let e := oldOther111[0]'bound
  have included : e ∈ oldOther111 := List.getElem_mem (l := oldOther111) bound
  exact oldOther111_first_cover order e.2 included

theorem fixedOriginalNineDisposition_580 : OriginalNineDispositionAt 580 := by
  intro r found
  have fixed : originalNineRows[580]? = some [448, 504, 504, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther111.length := by decide +kernel
  let e := oldOther111[1]'bound
  have included : e ∈ oldOther111 := List.getElem_mem (l := oldOther111) bound
  exact oldOther111_first_cover order e.2 included

theorem fixedOriginalNineDisposition_581 : OriginalNineDispositionAt 581 := by
  intro r found
  have fixed : originalNineRows[581]? = some [448, 504, 504, 480, 480, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther112.length := by decide +kernel
  let e := oldOther112[0]'bound
  have included : e ∈ oldOther112 := List.getElem_mem (l := oldOther112) bound
  exact oldOther112_first_cover order e.2 included

theorem fixedOriginalNineDisposition_582 : OriginalNineDispositionAt 582 := by
  intro r found
  have fixed : originalNineRows[582]? = some [456, 440, 496, 0, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 12 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[12]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_583 : OriginalNineDispositionAt 583 := by
  intro r found
  have fixed : originalNineRows[583]? = some [456, 496, 504, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_584 : OriginalNineDispositionAt 584 := by
  intro r found
  have fixed : originalNineRows[584]? = some [456, 496, 504, 0, 0, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther112.length := by decide +kernel
  let e := oldOther112[1]'bound
  have included : e ∈ oldOther112 := List.getElem_mem (l := oldOther112) bound
  exact oldOther112_first_cover order e.2 included

theorem fixedOriginalNineDisposition_585 : OriginalNineDispositionAt 585 := by
  intro r found
  have fixed : originalNineRows[585]? = some [456, 496, 504, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 13 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[13]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_586 : OriginalNineDispositionAt 586 := by
  intro r found
  have fixed : originalNineRows[586]? = some [456, 496, 504, 0, 0, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther113.length := by decide +kernel
  let e := oldOther113[0]'bound
  have included : e ∈ oldOther113 := List.getElem_mem (l := oldOther113) bound
  exact oldOther113_first_cover order e.2 included

theorem fixedOriginalNineDisposition_587 : OriginalNineDispositionAt 587 := by
  intro r found
  have fixed : originalNineRows[587]? = some [456, 496, 504, 0, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 14 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[14]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_588 : OriginalNineDispositionAt 588 := by
  intro r found
  have fixed : originalNineRows[588]? = some [456, 496, 504, 0, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther113.length := by decide +kernel
  let e := oldOther113[1]'bound
  have included : e ∈ oldOther113 := List.getElem_mem (l := oldOther113) bound
  exact oldOther113_first_cover order e.2 included

theorem fixedOriginalNineDisposition_589 : OriginalNineDispositionAt 589 := by
  intro r found
  have fixed : originalNineRows[589]? = some [456, 496, 504, 0, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 15 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[15]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_590 : OriginalNineDispositionAt 590 := by
  intro r found
  have fixed : originalNineRows[590]? = some [456, 496, 504, 0, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther114.length := by decide +kernel
  let e := oldOther114[0]'bound
  have included : e ∈ oldOther114 := List.getElem_mem (l := oldOther114) bound
  exact oldOther114_first_cover order e.2 included

theorem fixedOriginalNineDisposition_591 : OriginalNineDispositionAt 591 := by
  intro r found
  have fixed : originalNineRows[591]? = some [456, 496, 504, 0, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther114.length := by decide +kernel
  let e := oldOther114[1]'bound
  have included : e ∈ oldOther114 := List.getElem_mem (l := oldOther114) bound
  exact oldOther114_first_cover order e.2 included

theorem fixedOriginalNineDisposition_592 : OriginalNineDispositionAt 592 := by
  intro r found
  have fixed : originalNineRows[592]? = some [456, 496, 504, 192, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 16 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[16]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_593 : OriginalNineDispositionAt 593 := by
  intro r found
  have fixed : originalNineRows[593]? = some [456, 496, 504, 320, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther115.length := by decide +kernel
  let e := oldOther115[0]'bound
  have included : e ∈ oldOther115 := List.getElem_mem (l := oldOther115) bound
  exact oldOther115_first_cover order e.2 included

theorem fixedOriginalNineDisposition_594 : OriginalNineDispositionAt 594 := by
  intro r found
  have fixed : originalNineRows[594]? = some [456, 496, 504, 320, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 17 < oldDeletion002.length := by decide +kernel
  let e := oldDeletion002[17]'bound
  have included : e ∈ oldDeletion002 := List.getElem_mem (l := oldDeletion002) bound
  exact oldDeletion002_first_cover order e.2 included

theorem fixedOriginalNineDisposition_595 : OriginalNineDispositionAt 595 := by
  intro r found
  have fixed : originalNineRows[595]? = some [456, 496, 504, 384, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[0]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_596 : OriginalNineDispositionAt 596 := by
  intro r found
  have fixed : originalNineRows[596]? = some [456, 496, 504, 384, 384, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther115.length := by decide +kernel
  let e := oldOther115[1]'bound
  have included : e ∈ oldOther115 := List.getElem_mem (l := oldOther115) bound
  exact oldOther115_first_cover order e.2 included

theorem fixedOriginalNineDisposition_597 : OriginalNineDispositionAt 597 := by
  intro r found
  have fixed : originalNineRows[597]? = some [456, 496, 504, 384, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldDeletion003.length := by decide +kernel
  let e := oldDeletion003[1]'bound
  have included : e ∈ oldDeletion003 := List.getElem_mem (l := oldDeletion003) bound
  exact oldDeletion003_first_cover order e.2 included

theorem fixedOriginalNineDisposition_598 : OriginalNineDispositionAt 598 := by
  intro r found
  have fixed : originalNineRows[598]? = some [456, 496, 504, 384, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther116.length := by decide +kernel
  let e := oldOther116[0]'bound
  have included : e ∈ oldOther116 := List.getElem_mem (l := oldOther116) bound
  exact oldOther116_first_cover order e.2 included

theorem fixedOriginalNineDisposition_599 : OriginalNineDispositionAt 599 := by
  intro r found
  have fixed : originalNineRows[599]? = some [456, 496, 504, 384, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther116.length := by decide +kernel
  let e := oldOther116[1]'bound
  have included : e ∈ oldOther116 := List.getElem_mem (l := oldOther116) bound
  exact oldOther116_first_cover order e.2 included

theorem originalNineDispositions_window024 (i : Nat) (inside : i ∈ List.range' 576 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 576 ∨ i = 577 ∨ i = 578 ∨ i = 579 ∨ i = 580 ∨ i = 581 ∨ i = 582 ∨ i = 583 ∨ i = 584 ∨ i = 585 ∨ i = 586 ∨ i = 587 ∨ i = 588 ∨ i = 589 ∨ i = 590 ∨ i = 591 ∨ i = 592 ∨ i = 593 ∨ i = 594 ∨ i = 595 ∨ i = 596 ∨ i = 597 ∨ i = 598 ∨ i = 599 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_576
  · exact fixedOriginalNineDisposition_577
  · exact fixedOriginalNineDisposition_578
  · exact fixedOriginalNineDisposition_579
  · exact fixedOriginalNineDisposition_580
  · exact fixedOriginalNineDisposition_581
  · exact fixedOriginalNineDisposition_582
  · exact fixedOriginalNineDisposition_583
  · exact fixedOriginalNineDisposition_584
  · exact fixedOriginalNineDisposition_585
  · exact fixedOriginalNineDisposition_586
  · exact fixedOriginalNineDisposition_587
  · exact fixedOriginalNineDisposition_588
  · exact fixedOriginalNineDisposition_589
  · exact fixedOriginalNineDisposition_590
  · exact fixedOriginalNineDisposition_591
  · exact fixedOriginalNineDisposition_592
  · exact fixedOriginalNineDisposition_593
  · exact fixedOriginalNineDisposition_594
  · exact fixedOriginalNineDisposition_595
  · exact fixedOriginalNineDisposition_596
  · exact fixedOriginalNineDisposition_597
  · exact fixedOriginalNineDisposition_598
  · exact fixedOriginalNineDisposition_599

#print axioms originalNineDispositions_window024

end FiniteTopology.R865SortedCorePrefix
