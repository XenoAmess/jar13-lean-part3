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

def elevenZeroEndpoint63Rows : Rows := [4094,0,0,0,0,0,0,0,34,96,140,208,766]

theorem elevenZeroEndpoint63Order : StrictOrder 13 elevenZeroEndpoint63Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint63CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint63Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint63Order 0

def elevenZeroEndpoint63SourceRows : Rows := [126,0,0,0,0,0,0,126]

theorem elevenZeroEndpoint63SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint63Order)) 6 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint63Rows) [8,5,7,7,7] =
      some (8,elevenZeroEndpoint63SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint63Order reduced
  apply (sound 6).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,7],[[0,1,2,3,4,5,6,7],[1,1,2,3,4,5,6,7],[7,7,2,3,4,5,6,7]]⟩,⟨[0,2,7],[[0,1,2,3,4,5,6,7],[2,1,2,3,4,5,6,7],[7,1,7,3,4,5,6,7]]⟩,⟨[0,3,7],[[0,1,2,3,4,5,6,7],[3,1,2,3,4,5,6,7],[7,1,2,7,4,5,6,7]]⟩,⟨[0,4,7],[[0,1,2,3,4,5,6,7],[4,1,2,3,4,5,6,7],[7,1,2,3,7,5,6,7]]⟩,⟨[0,5,7],[[0,1,2,3,4,5,6,7],[5,1,2,3,4,5,6,7],[7,1,2,3,4,7,6,7]]⟩,⟨[0,6,7],[[0,1,2,3,4,5,6,7],[6,1,2,3,4,5,6,7],[7,1,2,3,4,5,7,7]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,3],⟨[0,1,3,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,4],⟨[0,1,4,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,5],⟨[0,1,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,6],⟨[0,1,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,3],⟨[0,2,3,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,4],⟨[0,2,4,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,5],⟨[0,2,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,6],⟨[0,2,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[3,4],⟨[0,3,4,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[3,5],⟨[0,3,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[3,6],⟨[0,3,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[4,5],⟨[0,4,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[4,6],⟨[0,4,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[5,6],⟨[0,5,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5,6] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint63TargetRows : Rows := [0,0,0,0,0,0,0,17,70,104,127]

theorem elevenZeroEndpoint63TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint63CutOrder)) 3 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint63Rows (0 : Fin 13)) [8] =
      some (11,elevenZeroEndpoint63TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint63CutOrder reduced
  apply (sound 3).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,3,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,0,8,9,10],[10,1,2,3,4,5,6,10,8,9,10],[10,1,2,3,4,5,6,10,1,9,10],[10,10,2,3,4,5,6,10,10,9,10],[10,10,2,3,4,5,6,10,10,3,10],[10,10,2,10,4,5,6,10,10,10,10]]⟩,⟨[0,2,5,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,0,8,9,10],[10,1,2,3,4,5,6,10,8,9,10],[10,1,2,3,4,5,6,10,2,9,10],[10,1,10,3,4,5,6,10,10,9,10],[10,1,10,3,4,5,6,10,10,5,10],[10,1,10,3,4,10,6,10,10,10,10]]⟩,⟨[4,6,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,4,8,9,10],[0,1,2,3,10,5,6,10,8,9,10],[0,1,2,3,10,5,6,10,6,9,10],[0,1,2,3,10,5,6,10,6,6,10],[0,1,2,3,10,5,10,10,10,10,10]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[1,2,8,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,6],⟨[1,6,8,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,6],⟨[2,6,8,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩])
  decide +kernel

theorem elevenZeroEndpoint63Profile : HasAtlasProfile (ofRows elevenZeroEndpoint63Order (0 : Fin 13)) 6 1 3 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint63Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint63SourceCategory elevenZeroEndpoint63TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint63Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint63Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint63Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint63Order 0 (by decide +kernel)

theorem elevenZeroEndpoint63Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint63Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint63Order (by decide +kernel)

#print axioms elevenZeroEndpoint63Profile
#print axioms elevenZeroEndpoint63Irreducible
#print axioms elevenZeroEndpoint63Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
