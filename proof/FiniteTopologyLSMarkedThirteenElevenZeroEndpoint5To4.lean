module

public import FiniteTopologyLSMarkedSingleOutsiderOrdinaryChecks
public import FiniteTopologyLSMarkedThirteenOneSideTrappedClique
public import FiniteTopologyLSMarkedThirteenUpperLinkGeometry
public import FiniteTopologyLSMarkedOutsiderListEuler

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def elevenZeroEndpoint54Rows : Rows := [4094,0,0,0,0,0,0,0,34,96,192,156,1790]

theorem elevenZeroEndpoint54Order : StrictOrder 13 elevenZeroEndpoint54Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint54CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint54Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint54Order 0

def elevenZeroEndpoint54SourceRows : Rows := [62,0,0,0,0,0,62]

theorem elevenZeroEndpoint54SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint54Order)) 5 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint54Rows) [8,5,7,5,6,6] =
      some (7,elevenZeroEndpoint54SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint54Order reduced
  apply (sound 5).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,6],[[0,1,2,3,4,5,6],[1,1,2,3,4,5,6],[6,6,2,3,4,5,6]]⟩,⟨[0,2,6],[[0,1,2,3,4,5,6],[2,1,2,3,4,5,6],[6,1,6,3,4,5,6]]⟩,⟨[0,3,6],[[0,1,2,3,4,5,6],[3,1,2,3,4,5,6],[6,1,2,6,4,5,6]]⟩,⟨[0,4,6],[[0,1,2,3,4,5,6],[4,1,2,3,4,5,6],[6,1,2,3,6,5,6]]⟩,⟨[0,5,6],[[0,1,2,3,4,5,6],[5,1,2,3,4,5,6],[6,1,2,3,4,6,6]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[1,3],⟨[0,1,3,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[1,4],⟨[0,1,4,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[1,5],⟨[0,1,5,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[2,3],⟨[0,2,3,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[2,4],⟨[0,2,4,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[2,5],⟨[0,2,5,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[3,4],⟨[0,3,4,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[3,5],⟨[0,3,5,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[4,5],⟨[0,4,5,6],[[0,1,2,3,4,5,6]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint54TargetRows : Rows := [0,0,0,0,0,0,17,46,63]

theorem elevenZeroEndpoint54TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint54CutOrder)) 4 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint54Rows (0 : Fin 13)) [8,5,7] =
      some (9,elevenZeroEndpoint54TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint54CutOrder reduced
  apply (sound 4).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,6,7,8],[[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,0,7,8],[8,1,2,3,4,5,8,7,8],[8,1,2,3,4,5,8,1,8],[8,8,2,3,4,5,8,8,8]]⟩,⟨[0,2,6,7,8],[[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,0,7,8],[8,1,2,3,4,5,8,7,8],[8,1,2,3,4,5,8,2,8],[8,1,8,3,4,5,8,8,8]]⟩,⟨[0,3,6,7,8],[[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,0,7,8],[8,1,2,3,4,5,8,7,8],[8,1,2,3,4,5,8,3,8],[8,1,2,8,4,5,8,8,8]]⟩,⟨[4,5,6,7,8],[[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,4,7,8],[0,1,2,3,8,5,8,7,8],[0,1,2,3,8,5,8,5,8],[0,1,2,3,8,8,8,8,8]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[1,2,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,3],⟨[1,3,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,5],⟨[1,5,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,3],⟨[2,3,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,5],⟨[2,5,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[3,5],⟨[3,5,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,5] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem elevenZeroEndpoint54Profile : HasAtlasProfile (ofRows elevenZeroEndpoint54Order (0 : Fin 13)) 5 1 4 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint54Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint54SourceCategory elevenZeroEndpoint54TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint54Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint54Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint54Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint54Order 0 (by decide +kernel)

theorem elevenZeroEndpoint54Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint54Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint54Order (by decide +kernel)

#print axioms elevenZeroEndpoint54Profile
#print axioms elevenZeroEndpoint54Irreducible
#print axioms elevenZeroEndpoint54Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
