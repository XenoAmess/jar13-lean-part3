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

def elevenZeroEndpoint64Rows : Rows := [4094,0,0,0,0,0,0,0,34,96,192,156,1278]

theorem elevenZeroEndpoint64Order : StrictOrder 13 elevenZeroEndpoint64Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint64CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint64Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint64Order 0

def elevenZeroEndpoint64SourceRows : Rows := [126,0,0,0,0,0,0,126]

theorem elevenZeroEndpoint64SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint64Order)) 6 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint64Rows) [8,8,6,7,7] =
      some (8,elevenZeroEndpoint64SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint64Order reduced
  apply (sound 6).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,7],[[0,1,2,3,4,5,6,7],[1,1,2,3,4,5,6,7],[7,7,2,3,4,5,6,7]]⟩,⟨[0,2,7],[[0,1,2,3,4,5,6,7],[2,1,2,3,4,5,6,7],[7,1,7,3,4,5,6,7]]⟩,⟨[0,3,7],[[0,1,2,3,4,5,6,7],[3,1,2,3,4,5,6,7],[7,1,2,7,4,5,6,7]]⟩,⟨[0,4,7],[[0,1,2,3,4,5,6,7],[4,1,2,3,4,5,6,7],[7,1,2,3,7,5,6,7]]⟩,⟨[0,5,7],[[0,1,2,3,4,5,6,7],[5,1,2,3,4,5,6,7],[7,1,2,3,4,7,6,7]]⟩,⟨[0,6,7],[[0,1,2,3,4,5,6,7],[6,1,2,3,4,5,6,7],[7,1,2,3,4,5,7,7]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,3],⟨[0,1,3,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,4],⟨[0,1,4,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,5],⟨[0,1,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,6],⟨[0,1,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,3],⟨[0,2,3,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,4],⟨[0,2,4,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,5],⟨[0,2,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,6],⟨[0,2,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[3,4],⟨[0,3,4,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[3,5],⟨[0,3,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[3,6],⟨[0,3,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[4,5],⟨[0,4,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[4,6],⟨[0,4,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[5,6],⟨[0,5,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5,6] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint64TargetRows : Rows := [0,0,0,0,0,0,0,17,48,78,127]

theorem elevenZeroEndpoint64TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint64CutOrder)) 4 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint64Rows (0 : Fin 13)) [9] =
      some (11,elevenZeroEndpoint64TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint64CutOrder reduced
  apply (sound 4).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[1,4,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,4,8,9,10],[0,1,2,3,4,5,6,4,4,9,10],[0,1,2,3,10,5,6,10,10,9,10],[0,1,2,3,10,5,6,10,10,1,10],[0,10,2,3,10,5,6,10,10,10,10]]⟩,⟨[2,4,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,4,8,9,10],[0,1,2,3,4,5,6,4,4,9,10],[0,1,2,3,10,5,6,10,10,9,10],[0,1,2,3,10,5,6,10,10,2,10],[0,1,10,3,10,5,6,10,10,10,10]]⟩,⟨[3,4,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,4,8,9,10],[0,1,2,3,4,5,6,4,4,9,10],[0,1,2,3,10,5,6,10,10,9,10],[0,1,2,3,10,5,6,10,10,3,10],[0,1,2,10,10,5,6,10,10,10,10]]⟩,⟨[0,5,6,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,0,8,9,10],[10,1,2,3,4,5,6,10,8,9,10],[10,1,2,3,4,5,6,10,5,9,10],[10,1,2,3,4,10,6,10,10,9,10],[10,1,2,3,4,10,6,10,10,6,10],[10,1,2,3,4,10,10,10,10,10,10]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[1,2,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,3],⟨[1,3,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,6],⟨[1,6,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,3],⟨[2,3,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,6],⟨[2,6,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[3,6],⟨[3,6,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,6] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem elevenZeroEndpoint64Profile : HasAtlasProfile (ofRows elevenZeroEndpoint64Order (0 : Fin 13)) 6 1 4 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint64Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint64SourceCategory elevenZeroEndpoint64TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint64Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint64Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint64Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint64Order 0 (by decide +kernel)

theorem elevenZeroEndpoint64Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint64Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint64Order (by decide +kernel)

#print axioms elevenZeroEndpoint64Profile
#print axioms elevenZeroEndpoint64Irreducible
#print axioms elevenZeroEndpoint64Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
