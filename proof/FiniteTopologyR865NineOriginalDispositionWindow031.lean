module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther165
public import FiniteTopologyR865NineOldTargetOther166
public import FiniteTopologyR865NineOldTargetOther167
public import FiniteTopologyR865NineOldTargetOther168
public import FiniteTopologyR865NineOldTargetDeletion005
public import FiniteTopologyR865NineOldTargetOther169
public import FiniteTopologyR865NineOldTargetOther170
public import FiniteTopologyR865NineOldTargetDeletion006

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem fixedOriginalNineDisposition_744 : OriginalNineDispositionAt 744 := by
  intro r found
  have fixed : originalNineRows[744]? = some [496, 504, 504, 480, 448, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther165.length := by decide +kernel
  let e := oldOther165[0]'bound
  have included : e ∈ oldOther165 := List.getElem_mem (l := oldOther165) bound
  exact oldOther165_first_cover order e.2 included

theorem fixedOriginalNineDisposition_745 : OriginalNineDispositionAt 745 := by
  intro r found
  have fixed : originalNineRows[745]? = some [504, 504, 504, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_746 : OriginalNineDispositionAt 746 := by
  intro r found
  have fixed : originalNineRows[746]? = some [504, 504, 504, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther166.length := by decide +kernel
  let e := oldOther166[0]'bound
  have included : e ∈ oldOther166 := List.getElem_mem (l := oldOther166) bound
  exact oldOther166_first_cover order e.2 included

theorem fixedOriginalNineDisposition_747 : OriginalNineDispositionAt 747 := by
  intro r found
  have fixed : originalNineRows[747]? = some [504, 504, 504, 0, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther167.length := by decide +kernel
  let e := oldOther167[0]'bound
  have included : e ∈ oldOther167 := List.getElem_mem (l := oldOther167) bound
  exact oldOther167_first_cover order e.2 included

theorem fixedOriginalNineDisposition_748 : OriginalNineDispositionAt 748 := by
  intro r found
  have fixed : originalNineRows[748]? = some [504, 504, 504, 0, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther168.length := by decide +kernel
  let e := oldOther168[0]'bound
  have included : e ∈ oldOther168 := List.getElem_mem (l := oldOther168) bound
  exact oldOther168_first_cover order e.2 included

theorem fixedOriginalNineDisposition_749 : OriginalNineDispositionAt 749 := by
  intro r found
  have fixed : originalNineRows[749]? = some [504, 504, 504, 192, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 7 < oldDeletion005.length := by decide +kernel
  let e := oldDeletion005[7]'bound
  have included : e ∈ oldDeletion005 := List.getElem_mem (l := oldDeletion005) bound
  exact oldDeletion005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_750 : OriginalNineDispositionAt 750 := by
  intro r found
  have fixed : originalNineRows[750]? = some [504, 504, 504, 320, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 8 < oldDeletion005.length := by decide +kernel
  let e := oldDeletion005[8]'bound
  have included : e ∈ oldDeletion005 := List.getElem_mem (l := oldDeletion005) bound
  exact oldDeletion005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_751 : OriginalNineDispositionAt 751 := by
  intro r found
  have fixed : originalNineRows[751]? = some [504, 504, 504, 384, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 9 < oldDeletion005.length := by decide +kernel
  let e := oldDeletion005[9]'bound
  have included : e ∈ oldDeletion005 := List.getElem_mem (l := oldDeletion005) bound
  exact oldDeletion005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_752 : OriginalNineDispositionAt 752 := by
  intro r found
  have fixed : originalNineRows[752]? = some [504, 504, 504, 384, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther169.length := by decide +kernel
  let e := oldOther169[0]'bound
  have included : e ∈ oldOther169 := List.getElem_mem (l := oldOther169) bound
  exact oldOther169_first_cover order e.2 included

theorem fixedOriginalNineDisposition_753 : OriginalNineDispositionAt 753 := by
  intro r found
  have fixed : originalNineRows[753]? = some [504, 504, 504, 448, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther170.length := by decide +kernel
  let e := oldOther170[0]'bound
  have included : e ∈ oldOther170 := List.getElem_mem (l := oldOther170) bound
  exact oldOther170_first_cover order e.2 included

theorem fixedOriginalNineDisposition_754 : OriginalNineDispositionAt 754 := by
  intro r found
  have fixed : originalNineRows[754]? = some [504, 504, 504, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 10 < oldDeletion005.length := by decide +kernel
  let e := oldDeletion005[10]'bound
  have included : e ∈ oldDeletion005 := List.getElem_mem (l := oldDeletion005) bound
  exact oldDeletion005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_755 : OriginalNineDispositionAt 755 := by
  intro r found
  have fixed : originalNineRows[755]? = some [504, 504, 504, 480, 480, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 11 < oldDeletion005.length := by decide +kernel
  let e := oldDeletion005[11]'bound
  have included : e ∈ oldDeletion005 := List.getElem_mem (l := oldDeletion005) bound
  exact oldDeletion005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_756 : OriginalNineDispositionAt 756 := by
  intro r found
  have fixed : originalNineRows[756]? = some [508, 508, 0, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

theorem fixedOriginalNineDisposition_757 : OriginalNineDispositionAt 757 := by
  intro r found
  have fixed : originalNineRows[757]? = some [508, 508, 0, 0, 0, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 12 < oldDeletion005.length := by decide +kernel
  let e := oldDeletion005[12]'bound
  have included : e ∈ oldDeletion005 := List.getElem_mem (l := oldDeletion005) bound
  exact oldDeletion005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_758 : OriginalNineDispositionAt 758 := by
  intro r found
  have fixed : originalNineRows[758]? = some [508, 508, 0, 0, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 13 < oldDeletion005.length := by decide +kernel
  let e := oldDeletion005[13]'bound
  have included : e ∈ oldDeletion005 := List.getElem_mem (l := oldDeletion005) bound
  exact oldDeletion005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_759 : OriginalNineDispositionAt 759 := by
  intro r found
  have fixed : originalNineRows[759]? = some [508, 508, 0, 0, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 14 < oldDeletion005.length := by decide +kernel
  let e := oldDeletion005[14]'bound
  have included : e ∈ oldDeletion005 := List.getElem_mem (l := oldDeletion005) bound
  exact oldDeletion005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_760 : OriginalNineDispositionAt 760 := by
  intro r found
  have fixed : originalNineRows[760]? = some [508, 508, 0, 192, 320, 384, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 15 < oldDeletion005.length := by decide +kernel
  let e := oldDeletion005[15]'bound
  have included : e ∈ oldDeletion005 := List.getElem_mem (l := oldDeletion005) bound
  exact oldDeletion005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_761 : OriginalNineDispositionAt 761 := by
  intro r found
  have fixed : originalNineRows[761]? = some [508, 508, 0, 320, 384, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 16 < oldDeletion005.length := by decide +kernel
  let e := oldDeletion005[16]'bound
  have included : e ∈ oldDeletion005 := List.getElem_mem (l := oldDeletion005) bound
  exact oldDeletion005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_762 : OriginalNineDispositionAt 762 := by
  intro r found
  have fixed : originalNineRows[762]? = some [508, 508, 0, 384, 384, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 17 < oldDeletion005.length := by decide +kernel
  let e := oldDeletion005[17]'bound
  have included : e ∈ oldDeletion005 := List.getElem_mem (l := oldDeletion005) bound
  exact oldDeletion005_first_cover order e.2 included

theorem fixedOriginalNineDisposition_763 : OriginalNineDispositionAt 763 := by
  intro r found
  have fixed : originalNineRows[763]? = some [508, 508, 0, 384, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldDeletion006.length := by decide +kernel
  let e := oldDeletion006[0]'bound
  have included : e ∈ oldDeletion006 := List.getElem_mem (l := oldDeletion006) bound
  exact oldDeletion006_first_cover order e.2 included

theorem fixedOriginalNineDisposition_764 : OriginalNineDispositionAt 764 := by
  intro r found
  have fixed : originalNineRows[764]? = some [508, 508, 0, 448, 448, 448, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 1 < oldDeletion006.length := by decide +kernel
  let e := oldDeletion006[1]'bound
  have included : e ∈ oldDeletion006 := List.getElem_mem (l := oldDeletion006) bound
  exact oldDeletion006_first_cover order e.2 included

theorem fixedOriginalNineDisposition_765 : OriginalNineDispositionAt 765 := by
  intro r found
  have fixed : originalNineRows[765]? = some [508, 508, 0, 480, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 2 < oldDeletion006.length := by decide +kernel
  let e := oldDeletion006[2]'bound
  have included : e ∈ oldDeletion006 := List.getElem_mem (l := oldDeletion006) bound
  exact oldDeletion006_first_cover order e.2 included

theorem fixedOriginalNineDisposition_766 : OriginalNineDispositionAt 766 := by
  intro r found
  have fixed : originalNineRows[766]? = some [508, 508, 0, 480, 480, 384, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 3 < oldDeletion006.length := by decide +kernel
  let e := oldDeletion006[3]'bound
  have included : e ∈ oldDeletion006 := List.getElem_mem (l := oldDeletion006) bound
  exact oldDeletion006_first_cover order e.2 included

theorem fixedOriginalNineDisposition_767 : OriginalNineDispositionAt 767 := by
  intro r found
  have fixed : originalNineRows[767]? = some [508, 508, 96, 384, 480, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 4 < oldDeletion006.length := by decide +kernel
  let e := oldDeletion006[4]'bound
  have included : e ∈ oldDeletion006 := List.getElem_mem (l := oldDeletion006) bound
  exact oldDeletion006_first_cover order e.2 included

theorem originalNineDispositions_window031 (i : Nat) (inside : i ∈ List.range' 744 24) :
    OriginalNineDispositionAt i := by
  have limits := List.mem_range'_1.mp inside
  have choice : i = 744 ∨ i = 745 ∨ i = 746 ∨ i = 747 ∨ i = 748 ∨ i = 749 ∨ i = 750 ∨ i = 751 ∨ i = 752 ∨ i = 753 ∨ i = 754 ∨ i = 755 ∨ i = 756 ∨ i = 757 ∨ i = 758 ∨ i = 759 ∨ i = 760 ∨ i = 761 ∨ i = 762 ∨ i = 763 ∨ i = 764 ∨ i = 765 ∨ i = 766 ∨ i = 767 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fixedOriginalNineDisposition_744
  · exact fixedOriginalNineDisposition_745
  · exact fixedOriginalNineDisposition_746
  · exact fixedOriginalNineDisposition_747
  · exact fixedOriginalNineDisposition_748
  · exact fixedOriginalNineDisposition_749
  · exact fixedOriginalNineDisposition_750
  · exact fixedOriginalNineDisposition_751
  · exact fixedOriginalNineDisposition_752
  · exact fixedOriginalNineDisposition_753
  · exact fixedOriginalNineDisposition_754
  · exact fixedOriginalNineDisposition_755
  · exact fixedOriginalNineDisposition_756
  · exact fixedOriginalNineDisposition_757
  · exact fixedOriginalNineDisposition_758
  · exact fixedOriginalNineDisposition_759
  · exact fixedOriginalNineDisposition_760
  · exact fixedOriginalNineDisposition_761
  · exact fixedOriginalNineDisposition_762
  · exact fixedOriginalNineDisposition_763
  · exact fixedOriginalNineDisposition_764
  · exact fixedOriginalNineDisposition_765
  · exact fixedOriginalNineDisposition_766
  · exact fixedOriginalNineDisposition_767

#print axioms originalNineDispositions_window031

end FiniteTopology.R865SortedCorePrefix
