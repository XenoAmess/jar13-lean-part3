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

def elevenZeroEndpoint75Rows : Rows := [4094,0,0,0,0,0,0,0,0,384,134,376,1022]

theorem elevenZeroEndpoint75Order : StrictOrder 13 elevenZeroEndpoint75Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint75CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint75Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint75Order 0

def elevenZeroEndpoint75SourceRows : Rows := [254,0,0,0,0,0,0,0,254]

theorem elevenZeroEndpoint75SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint75Order)) 7 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint75Rows) [10,7,8,8] =
      some (9,elevenZeroEndpoint75SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint75Order reduced
  apply (sound 7).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,8],[[0,1,2,3,4,5,6,7,8],[1,1,2,3,4,5,6,7,8],[8,8,2,3,4,5,6,7,8]]⟩,⟨[0,2,8],[[0,1,2,3,4,5,6,7,8],[2,1,2,3,4,5,6,7,8],[8,1,8,3,4,5,6,7,8]]⟩,⟨[0,3,8],[[0,1,2,3,4,5,6,7,8],[3,1,2,3,4,5,6,7,8],[8,1,2,8,4,5,6,7,8]]⟩,⟨[0,4,8],[[0,1,2,3,4,5,6,7,8],[4,1,2,3,4,5,6,7,8],[8,1,2,3,8,5,6,7,8]]⟩,⟨[0,5,8],[[0,1,2,3,4,5,6,7,8],[5,1,2,3,4,5,6,7,8],[8,1,2,3,4,8,6,7,8]]⟩,⟨[0,6,8],[[0,1,2,3,4,5,6,7,8],[6,1,2,3,4,5,6,7,8],[8,1,2,3,4,5,8,7,8]]⟩,⟨[0,7,8],[[0,1,2,3,4,5,6,7,8],[7,1,2,3,4,5,6,7,8],[8,1,2,3,4,5,6,8,8]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,3],⟨[0,1,3,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,4],⟨[0,1,4,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,5],⟨[0,1,5,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,6],⟨[0,1,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,7],⟨[0,1,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,3],⟨[0,2,3,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,4],⟨[0,2,4,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,5],⟨[0,2,5,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,6],⟨[0,2,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,7],⟨[0,2,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[3,4],⟨[0,3,4,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[3,5],⟨[0,3,5,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[3,6],⟨[0,3,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[3,7],⟨[0,3,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[4,5],⟨[0,4,5,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[4,6],⟨[0,4,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[4,7],⟨[0,4,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[5,6],⟨[0,5,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[5,7],⟨[0,5,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[6,7],⟨[0,6,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5,6,7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint75TargetRows : Rows := [0,0,0,0,0,0,0,0,67,188,255]

theorem elevenZeroEndpoint75TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint75CutOrder)) 5 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint75Rows (0 : Fin 13)) [8] =
      some (11,elevenZeroEndpoint75TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint75CutOrder reduced
  apply (sound 5).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,2,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,0,9,10],[10,1,2,3,4,5,6,7,10,9,10],[10,1,2,3,4,5,6,7,10,2,10],[10,1,10,3,4,5,6,7,10,10,10]]⟩,⟨[0,3,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,0,9,10],[10,1,2,3,4,5,6,7,10,9,10],[10,1,2,3,4,5,6,7,10,3,10],[10,1,2,10,4,5,6,7,10,10,10]]⟩,⟨[0,4,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,0,9,10],[10,1,2,3,4,5,6,7,10,9,10],[10,1,2,3,4,5,6,7,10,4,10],[10,1,2,3,10,5,6,7,10,10,10]]⟩,⟨[1,5,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,1,9,10],[0,10,2,3,4,5,6,7,10,9,10],[0,10,2,3,4,5,6,7,10,5,10],[0,10,2,3,4,10,6,7,10,10,10]]⟩,⟨[6,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,6,9,10],[0,1,2,3,4,5,10,7,10,9,10],[0,1,2,3,4,5,10,7,10,7,10],[0,1,2,3,4,5,10,10,10,10,10]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[2,3],⟨[2,3,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,4],⟨[2,4,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,5],⟨[2,5,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,7],⟨[2,7,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[3,4],⟨[3,4,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[3,5],⟨[3,5,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[3,7],⟨[3,7,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[4,5],⟨[4,5,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[4,7],⟨[4,7,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[5,7],⟨[5,7,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [2,3,4,5,7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem elevenZeroEndpoint75Profile : HasAtlasProfile (ofRows elevenZeroEndpoint75Order (0 : Fin 13)) 7 1 5 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint75Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint75SourceCategory elevenZeroEndpoint75TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint75Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint75Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint75Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint75Order 0 (by decide +kernel)

theorem elevenZeroEndpoint75Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint75Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint75Order (by decide +kernel)

#print axioms elevenZeroEndpoint75Profile
#print axioms elevenZeroEndpoint75Irreducible
#print axioms elevenZeroEndpoint75Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
