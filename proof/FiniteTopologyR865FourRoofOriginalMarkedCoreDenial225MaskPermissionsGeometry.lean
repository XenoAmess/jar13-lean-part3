module

public import FiniteTopologyR865FourRoofOriginalMarkedCoreDenial225MaskPermissionsOriginalData

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial225

open Topology HomologyRowCertificate R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem nativeOrder : orderCheck 13 rows = true := by decide +kernel
theorem faceList : faces = firstSubdivisionFaces 13 rows := by decide +kernel
theorem incidence : checkSubdivisionRows faces subdivision = true := by decide +kernel
theorem facetsOK : firstCoverFacetsCheck 13 rows facets = true := by decide +kernel
theorem anchored : ∀ i : Fin facets.length, faces[(anchor i).val] = facets[i.val] := by decide +kernel

def originalWitnessChecker : BaseCocycleCoordinateWitness 13 86 26 → Bool :=
  baseWitnessCheck (orderCheck_sound nativeOrder)
    (subdivisionStrictOrder (orderCheck_sound nativeOrder) faceList incidence) facets anchor

#print axioms nativeOrder
#print axioms faceList
#print axioms incidence
#print axioms facetsOK
#print axioms anchored

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreeSourceCoreDenial225
