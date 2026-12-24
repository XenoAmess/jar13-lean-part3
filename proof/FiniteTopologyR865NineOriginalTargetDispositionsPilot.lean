module

public import FiniteTopologyR865NineOriginalTargetDispositions
public import FiniteTopologyR865NineOldTargetOther000

@[expose] public section

namespace FiniteTopology.R865SortedCorePrefix

open Topology ObstructionStructure


open NineTallOrdinaryThree R865NineOriginalPositiveCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem fixedOriginalNineDisposition_000 : OriginalNineDispositionAt 0 := by
  intro r found
  have fixed : originalNineRows[0]? = some [24, 480, 504, 0, 0, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inr (Or.inl (by decide +kernel))

#print axioms fixedOriginalNineDisposition_000

theorem fixedOriginalNineDisposition_015 : OriginalNineDispositionAt 15 := by
  intro r found
  have fixed : originalNineRows[15]? = some [48, 384, 464, 480, 0, 0, 384, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  apply Or.inr
  apply Or.inr
  intro order
  have bound : 0 < oldOther000.length := by decide +kernel
  let e := oldOther000[0]'bound
  have included : e ∈ oldOther000 := List.getElem_mem (l := oldOther000) bound
  exact oldOther000_first_cover order e.2 included


#print axioms fixedOriginalNineDisposition_015

theorem fixedOriginalNineDisposition_648 : OriginalNineDispositionAt 648 := by
  intro r found
  have fixed : originalNineRows[648]? = some [480, 480, 496, 496, 384, 0, 0, 0, 0] := by rfl
  have same := Option.some.inj (fixed.symm.trans found)
  subst r
  exact Or.inl rfl

#print axioms fixedOriginalNineDisposition_648

end FiniteTopology.R865SortedCorePrefix
