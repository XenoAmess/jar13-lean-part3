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

def elevenZeroEndpoint76Rows : Rows := [4094,0,0,0,0,0,0,0,0,130,384,380,1534]

theorem elevenZeroEndpoint76Order : StrictOrder 13 elevenZeroEndpoint76Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint76CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint76Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint76Order 0

def elevenZeroEndpoint76SourceRows : Rows := [254,0,0,0,0,0,0,0,254]

theorem elevenZeroEndpoint76SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint76Order)) 7 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint76Rows) [9,7,8,8] =
      some (9,elevenZeroEndpoint76SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint76Order reduced
  apply (sound 7).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,8],[[0,1,2,3,4,5,6,7,8],[1,1,2,3,4,5,6,7,8],[8,8,2,3,4,5,6,7,8]]⟩,⟨[0,2,8],[[0,1,2,3,4,5,6,7,8],[2,1,2,3,4,5,6,7,8],[8,1,8,3,4,5,6,7,8]]⟩,⟨[0,3,8],[[0,1,2,3,4,5,6,7,8],[3,1,2,3,4,5,6,7,8],[8,1,2,8,4,5,6,7,8]]⟩,⟨[0,4,8],[[0,1,2,3,4,5,6,7,8],[4,1,2,3,4,5,6,7,8],[8,1,2,3,8,5,6,7,8]]⟩,⟨[0,5,8],[[0,1,2,3,4,5,6,7,8],[5,1,2,3,4,5,6,7,8],[8,1,2,3,4,8,6,7,8]]⟩,⟨[0,6,8],[[0,1,2,3,4,5,6,7,8],[6,1,2,3,4,5,6,7,8],[8,1,2,3,4,5,8,7,8]]⟩,⟨[0,7,8],[[0,1,2,3,4,5,6,7,8],[7,1,2,3,4,5,6,7,8],[8,1,2,3,4,5,6,8,8]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,3],⟨[0,1,3,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,4],⟨[0,1,4,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,5],⟨[0,1,5,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,6],⟨[0,1,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,7],⟨[0,1,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,3],⟨[0,2,3,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,4],⟨[0,2,4,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,5],⟨[0,2,5,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,6],⟨[0,2,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,7],⟨[0,2,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[3,4],⟨[0,3,4,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[3,5],⟨[0,3,5,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[3,6],⟨[0,3,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[3,7],⟨[0,3,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[4,5],⟨[0,4,5,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[4,6],⟨[0,4,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[4,7],⟨[0,4,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[5,6],⟨[0,5,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[5,7],⟨[0,5,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[6,7],⟨[0,6,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5,6,7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint76TargetRows : Rows := [0,0,0,0,0,0,0,0,65,190,255]

theorem elevenZeroEndpoint76TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint76CutOrder)) 6 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint76Rows (0 : Fin 13)) [9] =
      some (11,elevenZeroEndpoint76TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint76CutOrder reduced
  apply (sound 6).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,0,9,10],[10,1,2,3,4,5,6,7,10,9,10],[10,1,2,3,4,5,6,7,10,1,10],[10,10,2,3,4,5,6,7,10,10,10]]⟩,⟨[0,2,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,0,9,10],[10,1,2,3,4,5,6,7,10,9,10],[10,1,2,3,4,5,6,7,10,2,10],[10,1,10,3,4,5,6,7,10,10,10]]⟩,⟨[0,3,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,0,9,10],[10,1,2,3,4,5,6,7,10,9,10],[10,1,2,3,4,5,6,7,10,3,10],[10,1,2,10,4,5,6,7,10,10,10]]⟩,⟨[0,4,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,0,9,10],[10,1,2,3,4,5,6,7,10,9,10],[10,1,2,3,4,5,6,7,10,4,10],[10,1,2,3,10,5,6,7,10,10,10]]⟩,⟨[0,5,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,0,9,10],[10,1,2,3,4,5,6,7,10,9,10],[10,1,2,3,4,5,6,7,10,5,10],[10,1,2,3,4,10,6,7,10,10,10]]⟩,⟨[6,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,6,9,10],[0,1,2,3,4,5,10,7,10,9,10],[0,1,2,3,4,5,10,7,10,7,10],[0,1,2,3,4,5,10,10,10,10,10]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[1,2,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,3],⟨[1,3,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,4],⟨[1,4,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,5],⟨[1,5,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,7],⟨[1,7,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,3],⟨[2,3,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,4],⟨[2,4,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,5],⟨[2,5,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,7],⟨[2,7,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[3,4],⟨[3,4,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[3,5],⟨[3,5,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[3,7],⟨[3,7,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[4,5],⟨[4,5,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[4,7],⟨[4,7,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[5,7],⟨[5,7,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5,7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem elevenZeroEndpoint76Profile : HasAtlasProfile (ofRows elevenZeroEndpoint76Order (0 : Fin 13)) 7 1 6 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint76Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint76SourceCategory elevenZeroEndpoint76TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint76Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint76Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint76Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint76Order 0 (by decide +kernel)

theorem elevenZeroEndpoint76Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint76Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint76Order (by decide +kernel)

#print axioms elevenZeroEndpoint76Profile
#print axioms elevenZeroEndpoint76Irreducible
#print axioms elevenZeroEndpoint76Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
