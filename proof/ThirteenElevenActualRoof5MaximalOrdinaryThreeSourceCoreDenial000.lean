module

public import FiniteTopologyLSBaseCocycleCoordinateDenial

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial000

open Topology HomologyRowCertificate
set_option maxRecDepth 24000
set_option maxHeartbeats 0

def rows : Rows := [3840, 192, 192, 1824, 1824, 1536, 0, 0, 0, 0, 0, 768, 3872]
def faces : Faces := [1, 2, 4, 8, 16, 32, 40, 48, 64, 66, 68, 128, 130, 132, 256, 257, 264, 272, 512, 513, 520, 528, 544, 552, 560, 1024, 1025, 1032, 1040, 1056, 1064, 1072, 2048, 2049, 2304, 2305, 2560, 2561, 4096, 4128, 4352, 4608, 4640, 5120, 5152, 6144, 6400, 6656]
def facets : List Nat := [132, 264, 272, 552, 560, 1025, 1064, 1072, 2305, 2561, 4640, 5152, 6400, 6656]
def subdivision : Rows := [180456292352, 4608, 9216, 1217462336, 2434924672, 22543775826112, 1082130432, 2164260864, 1536, 0, 0, 12288, 0, 0, 71519795642368, 34359738368, 0, 0, 147540749582336, 137438953472, 8388608, 16777216, 4398071676928, 0, 0, 26392506925056, 0, 1073741824, 2147483648, 17595407269888, 0, 0, 246556892594176, 171798691840, 70403103916032, 0, 140874927308800, 0, 280925220896768, 21990232555520, 70368744177664, 145135534866432, 0, 17592186044416, 0, 211106232532992, 0, 0]
def anchor : Fin 14 → Fin 48 := ![13, 16, 17, 23, 24, 26, 30, 31, 35, 37, 42, 44, 46, 47]
private def certificate : BaseCocycleCoordinateCertificate 13 48 14 :=
  ⟨#[
  .coordinate ⟨[0, 11], [2, 5, 11, 13, 25, 29, 38, 39, 43, 44], #[0, 0, 16134, 0, 0, 281474976694521, 0, 0, 0, 0, 0, 16134, 0, 16134, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976694521, 0, 0, 0, 281474976694521, 0, 0, 0, 0, 0, 0, 0, 0, 281474976694521, 281474976694521, 0, 0, 0, 281474976694521, 281474976694521, 0, 0, 0]⟩,
  .coordinate ⟨[0, 7], [2, 4, 5, 7, 11, 13, 25, 28, 29, 31], #[0, 0, 16134, 0, 281474976694521, 281474976694521, 0, 281474976694521, 0, 0, 0, 16134, 0, 16134, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976694521, 0, 0, 281474976694521, 281474976694521, 0, 281474976694521, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  .coordinate ⟨[0, 6], [2, 3, 5, 6, 11, 13, 25, 27, 29, 30], #[0, 0, 16134, 281474976694521, 0, 281474976694521, 281474976694521, 0, 0, 0, 0, 16134, 0, 16134, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976694521, 0, 281474976694521, 0, 281474976694521, 281474976694521, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  .coordinate ⟨[0, 5], [0, 2, 11, 13, 25, 26], #[281474976694521, 0, 16134, 0, 0, 0, 0, 0, 0, 0, 0, 16134, 0, 16134, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976694521, 281474976694521, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  .coordinate ⟨[0, 9], [0, 2, 11, 13, 18, 19, 32, 33, 36, 37], #[281474976694521, 0, 16134, 0, 0, 0, 0, 0, 0, 0, 0, 16134, 0, 16134, 0, 0, 0, 0, 281474976694521, 281474976694521, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281474976694521, 281474976694521, 0, 0, 281474976694521, 281474976694521, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  .cocycle (.edge ⟨30, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056, 4352, 4608, 5120, 6144]⟩⟩),
  .cocycle (.edge ⟨198, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056, 4352, 4608, 5120, 6144]⟩⟩),
  .cocycle (.edge ⟨1632, ⟨[(3,5), (0,9), (5,9), (0,10), (3,10)], [513, 2560, 4352, 6144]⟩⟩),
  .cocycle (.edge ⟨616, ⟨[(0,9), (3,9), (0,10), (3,10)], [513, 2560, 4352, 6144]⟩⟩),
  .cocycle (.edge ⟨624, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513, 2560, 4352, 6144]⟩⟩),
  .cocycle (.edge ⟨484, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056, 4352, 4608, 5120, 6144]⟩⟩),
  .cocycle (.edge ⟨4706, ⟨[(3,8), (0,10), (3,10), (0,11), (11,8)], [257, 2304, 4352]⟩⟩),
  .cocycle (.edge ⟨5140, ⟨[(4,5), (4,8), (12,5), (12,8)], [40, 528, 544, 1040, 1056, 4352, 4608, 5120, 6144]⟩⟩),
  .cocycle (.edge ⟨8458, ⟨[(0,8), (3,8), (3,9), (0,11), (11,9)], [257, 2304, 4352]⟩⟩),
  .cocycle (.edge ⟨10848, ⟨[(3,5), (0,9), (0,10), (3,10), (12,5), (12,9)], [513, 2560, 4352, 6144]⟩⟩)
  ], "AAiBAADNAAAEAAFLAAAGAAHTAAAIAAJPAAACAALXAAAAAAXDAAWHAAVJAAQFAAAKAAURAATbAAAaAAAcAAAUAAASAAAQAAhFAAgHAAfJAAeVAAdZAAAYAAAWAAAOAAASAAAQAAAMABCNABBLABATAA_PAA-XAAzDAAqFAAAMAAsHAAAQAAuJAAASAAwVAAAOAAyZAAAWAAAYAA1HAAAQAA3JAAASAA9FAA6RAAAUAA8bAAAcAAAaAAAKAAAAAAACAAAIAAAGAAAE"⟩

private theorem nativeOrder : orderCheck 13 rows = true := by decide +kernel
private theorem faceList : faces = firstSubdivisionFaces 13 rows := by decide +kernel
private theorem incidence : checkSubdivisionRows faces subdivision = true := by decide +kernel
private theorem facetsOK : firstCoverFacetsCheck 13 rows facets = true := by decide +kernel
private theorem anchored : ∀ i : Fin facets.length, faces[(anchor i).val] = facets[i.val] := by decide +kernel
private theorem checked :
    certificate.check (orderCheck_sound nativeOrder)
      (subdivisionStrictOrder (orderCheck_sound nativeOrder) faceList incidence) facets anchor false = true := by
  decide +kernel

theorem denies (ord : StrictOrder 13 rows) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 :=
  no_first_cover_of_base_cocycle_coordinate_certificate (facets := facets) ord faceList incidence facetsOK anchor
    anchored certificate false checked

#print axioms denies
end FiniteTopology.ThirteenElevenActualRoof5MaximalOrdinaryThreeSourceCoreDenial000
