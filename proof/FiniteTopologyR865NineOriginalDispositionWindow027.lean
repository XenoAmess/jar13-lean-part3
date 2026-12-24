module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOriginalTargetDispositionsPilot
public import FiniteTopologyR865NineOldTargetOther129
public import FiniteTopologyR865NineOldTargetDeletion004
public import FiniteTopologyR865NineOldTargetOther130
public import FiniteTopologyR865NineOldTargetOther131
public import FiniteTopologyR865NineOldTargetOther132
public import FiniteTopologyR865NineOldTargetOther133
public import FiniteTopologyR865NineOldTargetOther134
public import FiniteTopologyR865NineOldTargetOther135
public import FiniteTopologyR865NineOldTargetOther136
public import FiniteTopologyR865NineOldTargetOther137
public import FiniteTopologyR865NineOldTargetOther138
public import FiniteTopologyR865NineOldTargetOther139

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_649 : OriginalNineDispositionAt 649 := by
  intro r found
  have fixed : originalNineRows[649]? = some [480, 480, 496, 496, 384, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther129.length := by decide +kernel
  let e := oldOther129[1]'bound
  have included : e ∈ oldOther129 := List.getElem_mem (l := oldOther129) bound
  exact oldOther129_first_cover order e.2 included

theorem fixedOriginalNineDisposition_650 : OriginalNineDispositionAt 650 := by
  intro r found
  have fixed : originalNineRows[650]? = some [480, 480, 496, 496, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[1]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_651 : OriginalNineDispositionAt 651 := by
  intro r found
  have fixed : originalNineRows[651]? = some [480, 480, 496, 496, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther130.length := by decide +kernel
  let e := oldOther130[0]'bound
  have included : e ∈ oldOther130 := List.getElem_mem (l := oldOther130) bound
  exact oldOther130_first_cover order e.2 included

theorem fixedOriginalNineDisposition_652 : OriginalNineDispositionAt 652 := by
  intro r found
  have fixed : originalNineRows[652]? = some [480, 480, 496, 496, 448, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther131.length := by decide +kernel
  let e := oldOther131[0]'bound
  have included : e ∈ oldOther131 := List.getElem_mem (l := oldOther131) bound
  exact oldOther131_first_cover order e.2 included

theorem fixedOriginalNineDisposition_653 : OriginalNineDispositionAt 653 := by
  intro r found
  have fixed : originalNineRows[653]? = some [480, 496, 496, 496, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_654 : OriginalNineDispositionAt 654 := by
  intro r found
  have fixed : originalNineRows[654]? = some [480, 496, 496, 496, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther131.length := by decide +kernel
  let e := oldOther131[1]'bound
  have included : e ∈ oldOther131 := List.getElem_mem (l := oldOther131) bound
  exact oldOther131_first_cover order e.2 included

theorem fixedOriginalNineDisposition_655 : OriginalNineDispositionAt 655 := by
  intro r found
  have fixed : originalNineRows[655]? = some [480, 496, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther132.length := by decide +kernel
  let e := oldOther132[0]'bound
  have included : e ∈ oldOther132 := List.getElem_mem (l := oldOther132) bound
  exact oldOther132_first_cover order e.2 included

theorem fixedOriginalNineDisposition_656 : OriginalNineDispositionAt 656 := by
  intro r found
  have fixed : originalNineRows[656]? = some [480, 496, 496, 496, 384, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther133.length := by decide +kernel
  let e := oldOther133[0]'bound
  have included : e ∈ oldOther133 := List.getElem_mem (l := oldOther133) bound
  exact oldOther133_first_cover order e.2 included

theorem fixedOriginalNineDisposition_657 : OriginalNineDispositionAt 657 := by
  intro r found
  have fixed : originalNineRows[657]? = some [480, 496, 496, 496, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 2 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[2]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_658 : OriginalNineDispositionAt 658 := by
  intro r found
  have fixed : originalNineRows[658]? = some [480, 496, 496, 496, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther134.length := by decide +kernel
  let e := oldOther134[0]'bound
  have included : e ∈ oldOther134 := List.getElem_mem (l := oldOther134) bound
  exact oldOther134_first_cover order e.2 included

theorem fixedOriginalNineDisposition_659 : OriginalNineDispositionAt 659 := by
  intro r found
  have fixed : originalNineRows[659]? = some [480, 496, 496, 496, 448, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther135.length := by decide +kernel
  let e := oldOther135[0]'bound
  have included : e ∈ oldOther135 := List.getElem_mem (l := oldOther135) bound
  exact oldOther135_first_cover order e.2 included

theorem fixedOriginalNineDisposition_660 : OriginalNineDispositionAt 660 := by
  intro r found
  have fixed : originalNineRows[660]? = some [480, 504, 504, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_661 : OriginalNineDispositionAt 661 := by
  intro r found
  have fixed : originalNineRows[661]? = some [480, 504, 504, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther135.length := by decide +kernel
  let e := oldOther135[1]'bound
  have included : e ∈ oldOther135 := List.getElem_mem (l := oldOther135) bound
  exact oldOther135_first_cover order e.2 included

theorem fixedOriginalNineDisposition_662 : OriginalNineDispositionAt 662 := by
  intro r found
  have fixed : originalNineRows[662]? = some [480, 504, 504, 0, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther136.length := by decide +kernel
  let e := oldOther136[0]'bound
  have included : e ∈ oldOther136 := List.getElem_mem (l := oldOther136) bound
  exact oldOther136_first_cover order e.2 included

theorem fixedOriginalNineDisposition_663 : OriginalNineDispositionAt 663 := by
  intro r found
  have fixed : originalNineRows[663]? = some [480, 504, 504, 0, 384, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther136.length := by decide +kernel
  let e := oldOther136[1]'bound
  have included : e ∈ oldOther136 := List.getElem_mem (l := oldOther136) bound
  exact oldOther136_first_cover order e.2 included

theorem fixedOriginalNineDisposition_664 : OriginalNineDispositionAt 664 := by
  intro r found
  have fixed : originalNineRows[664]? = some [480, 504, 504, 0, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther137.length := by decide +kernel
  let e := oldOther137[0]'bound
  have included : e ∈ oldOther137 := List.getElem_mem (l := oldOther137) bound
  exact oldOther137_first_cover order e.2 included

theorem fixedOriginalNineDisposition_665 : OriginalNineDispositionAt 665 := by
  intro r found
  have fixed : originalNineRows[665]? = some [480, 504, 504, 0, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther137.length := by decide +kernel
  let e := oldOther137[1]'bound
  have included : e ∈ oldOther137 := List.getElem_mem (l := oldOther137) bound
  exact oldOther137_first_cover order e.2 included

theorem fixedOriginalNineDisposition_666 : OriginalNineDispositionAt 666 := by
  intro r found
  have fixed : originalNineRows[666]? = some [480, 504, 504, 0, 448, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther138.length := by decide +kernel
  let e := oldOther138[0]'bound
  have included : e ∈ oldOther138 := List.getElem_mem (l := oldOther138) bound
  exact oldOther138_first_cover order e.2 included

theorem fixedOriginalNineDisposition_667 : OriginalNineDispositionAt 667 := by
  intro r found
  have fixed : originalNineRows[667]? = some [480, 504, 504, 0, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther138.length := by decide +kernel
  let e := oldOther138[1]'bound
  have included : e ∈ oldOther138 := List.getElem_mem (l := oldOther138) bound
  exact oldOther138_first_cover order e.2 included

theorem fixedOriginalNineDisposition_668 : OriginalNineDispositionAt 668 := by
  intro r found
  have fixed : originalNineRows[668]? = some [480, 504, 504, 0, 480, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther139.length := by decide +kernel
  let e := oldOther139[0]'bound
  have included : e ∈ oldOther139 := List.getElem_mem (l := oldOther139) bound
  exact oldOther139_first_cover order e.2 included

theorem fixedOriginalNineDisposition_669 : OriginalNineDispositionAt 669 := by
  intro r found
  have fixed : originalNineRows[669]? = some [480, 504, 504, 96, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldOther139.length := by decide +kernel
  let e := oldOther139[1]'bound
  have included : e ∈ oldOther139 := List.getElem_mem (l := oldOther139) bound
  exact oldOther139_first_cover order e.2 included

theorem fixedOriginalNineDisposition_670 : OriginalNineDispositionAt 670 := by
  intro r found
  have fixed : originalNineRows[670]? = some [480, 504, 504, 192, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 3 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[3]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem fixedOriginalNineDisposition_671 : OriginalNineDispositionAt 671 := by
  intro r found
  have fixed : originalNineRows[671]? = some [480, 504, 504, 288, 448, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 4 < oldDeletion004.length := by decide +kernel
  let e := oldDeletion004[4]'bound
  have included : e ∈ oldDeletion004 := List.getElem_mem (l := oldDeletion004) bound
  exact oldDeletion004_first_cover order e.2 included

theorem originalNineDispositions_window027 (i : Nat) (inside : i ∈ List.range' 648 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 648 ∨ i = 649 ∨ i = 650 ∨ i = 651 ∨ i = 652 ∨ i = 653 ∨ i = 654 ∨ i = 655 ∨ i = 656 ∨ i = 657 ∨ i = 658 ∨ i = 659 ∨ i = 660 ∨ i = 661 ∨ i = 662 ∨ i = 663 ∨ i = 664 ∨ i = 665 ∨ i = 666 ∨ i = 667 ∨ i = 668 ∨ i = 669 ∨ i = 670 ∨ i = 671 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_648
  · exact fixedOriginalNineDisposition_649
  · exact fixedOriginalNineDisposition_650
  · exact fixedOriginalNineDisposition_651
  · exact fixedOriginalNineDisposition_652
  · exact fixedOriginalNineDisposition_653
  · exact fixedOriginalNineDisposition_654
  · exact fixedOriginalNineDisposition_655
  · exact fixedOriginalNineDisposition_656
  · exact fixedOriginalNineDisposition_657
  · exact fixedOriginalNineDisposition_658
  · exact fixedOriginalNineDisposition_659
  · exact fixedOriginalNineDisposition_660
  · exact fixedOriginalNineDisposition_661
  · exact fixedOriginalNineDisposition_662
  · exact fixedOriginalNineDisposition_663
  · exact fixedOriginalNineDisposition_664
  · exact fixedOriginalNineDisposition_665
  · exact fixedOriginalNineDisposition_666
  · exact fixedOriginalNineDisposition_667
  · exact fixedOriginalNineDisposition_668
  · exact fixedOriginalNineDisposition_669
  · exact fixedOriginalNineDisposition_670
  · exact fixedOriginalNineDisposition_671

#print axioms originalNineDispositions_window027

end FiniteTopology.R865SortedCorePrefix
