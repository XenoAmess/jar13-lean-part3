module

public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial084MaskOriginalData

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial084

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem nativeOrder : orderCheck 12 rows = true := by decide +kernel
theorem faceList : faces = firstSubdivisionFaces 12 rows := by decide +kernel
theorem incidence : checkSubdivisionRows faces subdivision = true := by decide +kernel
theorem facetsOK : firstCoverFacetsCheck 12 rows facets = true := by decide +kernel
theorem anchored : ∀ i : Fin facets.length, faces[(anchor i).val] = facets[i.val] := by decide +kernel

def originalWitnessChecker : BaseCocycleCoordinateWitness 12 86 24 → Bool :=
  baseWitnessCheck (orderCheck_sound nativeOrder)
    (subdivisionStrictOrder (orderCheck_sound nativeOrder) faceList incidence) facets anchor

#print axioms nativeOrder
#print axioms faceList
#print axioms incidence
#print axioms facetsOK
#print axioms anchored

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial084
