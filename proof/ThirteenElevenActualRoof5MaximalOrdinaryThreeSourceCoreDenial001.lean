module

public import FiniteTopologyLSBaseCocycleCoordinateDenial

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial001

open Topology HomologyRowCertificate
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def rows : Rows := [96, 96, 912, 1936, 768, 0, 0, 0, 0, 0, 384, 1920]
def faces : Faces := [1, 2, 4, 8, 16, 20, 24, 32, 33, 34, 64, 65, 66, 128, 132, 136, 256, 260, 264, 272, 276, 280, 512, 516, 520, 528, 532, 536, 1024, 1032, 1152, 1160, 1280, 1288, 2048, 2176, 2304, 2560, 3072, 3200, 3328]
def facets : List Nat := [66, 536, 1288, 2560, 3200]
def subdivision : Rows := [2304, 4608, 76693536, 11427676224, 238551136, 68157440, 136314880, 768, 0, 0, 6144, 0, 0, 587336826880, 0, 2147483648, 1181120069632, 1048576, 8592031744, 3145728, 0, 0, 137699000320, 67108864, 134217728, 201326592, 0, 0, 1940788346880, 10737418240, 551903297536, 0, 1108101562368, 0, 2164663517184, 549755813888, 1099511627776, 0, 1649267441664, 0, 0]
def anchor : Fin 5 → Fin 41 := ![12, 27, 33, 37, 39]
private def certificate : BaseCocycleCoordinateCertificate 12 41 5 :=
  ⟨#[
  .coordinate ⟨[0, 4], [1, 10, 12, 13, 28, 30, 34, 35, 38, 39], #[0, 8067, 0, 0, 0, 0, 0, 0, 0, 0, 8067, 0, 8067, 2199023247484, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2199023247484, 0, 2199023247484, 0, 0, 0, 2199023247484, 2199023247484, 0, 0, 2199023247484, 2199023247484, 0]⟩,
  .coordinate ⟨[0, 3], [1, 10, 12, 22, 34, 37], #[0, 8067, 0, 0, 0, 0, 0, 0, 0, 0, 8067, 0, 8067, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2199023247484, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2199023247484, 0, 0, 2199023247484, 0, 0, 0]⟩,
  .coordinate ⟨[0, 2], [1, 3, 10, 12, 16, 18, 28, 29, 32, 33], #[0, 8067, 0, 2199023247484, 0, 0, 0, 0, 0, 0, 8067, 0, 8067, 0, 0, 0, 2199023247484, 0, 2199023247484, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2199023247484, 2199023247484, 0, 0, 2199023247484, 2199023247484, 0, 0, 0, 0, 0, 0, 0]⟩,
  .coordinate ⟨[0, 1], [1, 3, 4, 6, 10, 12, 22, 24, 25, 27], #[0, 8067, 0, 2199023247484, 2199023247484, 0, 2199023247484, 0, 0, 0, 8067, 0, 8067, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2199023247484, 0, 2199023247484, 2199023247484, 0, 2199023247484, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  .cocycle (.edge ⟨30, ⟨[(3,9), (3,10), (10,7), (11,7), (11,9)], [20, 264, 272, 520, 528, 1280, 2304]⟩⟩)
  ], "AAKBAADDAAAGAAFFAAAEAAHHAAACAAJJAAAAAAAIAASDAARFAAQHAAPJAAAIAAAAAAACAAAEAAAG"⟩

private theorem nativeOrder : orderCheck 12 rows = true := by decide +kernel
private theorem faceList : faces = firstSubdivisionFaces 12 rows := by decide +kernel
private theorem incidence : checkSubdivisionRows faces subdivision = true := by decide +kernel
private theorem facetsOK : firstCoverFacetsCheck 12 rows facets = true := by decide +kernel
private theorem anchored : ∀ i : Fin facets.length, faces[(anchor i).val] = facets[i.val] := by decide +kernel
private theorem checked :
    certificate.check (orderCheck_sound nativeOrder)
      (subdivisionStrictOrder (orderCheck_sound nativeOrder) faceList incidence) facets anchor false = true := by
  decide +kernel

theorem denies (ord : StrictOrder 12 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  no_first_cover_of_base_cocycle_coordinate_certificate (facets := facets) ord faceList incidence facetsOK anchor
    anchored certificate false checked

#print axioms denies
end FiniteTopology.ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial001
