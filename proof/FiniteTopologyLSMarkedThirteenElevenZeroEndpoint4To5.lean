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

def elevenZeroEndpoint45Rows : Rows := [4094,0,0,0,0,0,0,80,96,112,752,894,510]

theorem elevenZeroEndpoint45Order : StrictOrder 13 elevenZeroEndpoint45Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint45CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint45Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint45Order 0

def elevenZeroEndpoint45SourceRows : Rows := [30,0,0,0,0,30]

theorem elevenZeroEndpoint45SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint45Order)) 4 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint45Rows) [10,9,5,7,7,4,4] =
      some (6,elevenZeroEndpoint45SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint45Order reduced
  apply (sound 4).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,5],[[0,1,2,3,4,5],[1,1,2,3,4,5],[5,5,2,3,4,5]]⟩,⟨[0,2,5],[[0,1,2,3,4,5],[2,1,2,3,4,5],[5,1,5,3,4,5]]⟩,⟨[0,3,5],[[0,1,2,3,4,5],[3,1,2,3,4,5],[5,1,2,5,4,5]]⟩,⟨[0,4,5],[[0,1,2,3,4,5],[4,1,2,3,4,5],[5,1,2,3,5,5]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,5],[[0,1,2,3,4,5]]⟩⟩,⟨[1,3],⟨[0,1,3,5],[[0,1,2,3,4,5]]⟩⟩,⟨[1,4],⟨[0,1,4,5],[[0,1,2,3,4,5]]⟩⟩,⟨[2,3],⟨[0,2,3,5],[[0,1,2,3,4,5]]⟩⟩,⟨[2,4],⟨[0,2,4,5],[[0,1,2,3,4,5]]⟩⟩,⟨[3,4],⟨[0,3,4,5],[[0,1,2,3,4,5]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint45TargetRows : Rows := [0,0,0,0,0,0,40,48,56,376,447,255]

theorem elevenZeroEndpoint45TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint45CutOrder)) 5 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint45Rows (0 : Fin 13)) [] =
      some (12,elevenZeroEndpoint45TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint45CutOrder reduced
  apply (sound 5).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,9,0,11],[11,1,2,3,4,5,6,7,8,9,11,11]]⟩,⟨[1,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,9,1,11],[0,11,2,3,4,5,6,7,8,9,11,11]]⟩,⟨[2,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,9,2,11],[0,1,11,3,4,5,6,7,8,9,11,11]]⟩,⟨[3,4,6,7,8,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,3,7,8,9,10,11],[0,1,2,3,4,5,3,4,8,9,10,11],[0,1,2,3,4,5,3,4,8,8,10,11],[0,1,2,3,4,5,3,4,10,10,10,11],[0,1,2,3,7,5,3,7,10,10,10,11],[0,1,2,3,5,5,3,5,10,10,10,11],[0,1,2,3,5,5,3,5,8,8,8,11],[0,1,2,3,5,5,3,5,9,9,9,11],[0,1,2,6,5,5,6,5,9,9,9,11],[0,1,2,5,5,5,5,5,9,9,9,11],[0,1,2,5,5,5,5,5,5,5,5,11],[0,1,2,5,5,5,5,5,5,5,5,5]]⟩,⟨[3,5,6,7,8,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,5,8,9,10,11],[0,1,2,3,4,5,6,5,8,9,8,11],[0,1,2,3,4,5,6,5,9,9,9,11],[0,1,2,6,4,5,6,5,9,9,9,11],[0,1,2,6,4,6,6,6,9,9,9,11],[0,1,2,6,4,6,6,6,6,6,6,11],[0,1,2,11,4,11,11,11,11,11,11,11]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[0,1],⟨[0,1,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[0,2],⟨[0,2,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[0,3],⟨[0,3,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[0,4],⟨[0,4,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,5,5,6,7,8,9,10,11],[0,1,2,3,7,5,6,7,8,9,10,11]]⟩⟩,⟨[0,5],⟨[0,5,10,11],[[0,1,2,3,4,4,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,7,6,7,8,9,10,11]]⟩⟩,⟨[1,2],⟨[1,2,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,3],⟨[1,3,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,4],⟨[1,4,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,5,5,6,7,8,9,10,11],[0,1,2,3,7,5,6,7,8,9,10,11]]⟩⟩,⟨[1,5],⟨[1,5,10,11],[[0,1,2,3,4,4,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,7,6,7,8,9,10,11]]⟩⟩,⟨[2,3],⟨[2,3,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,4],⟨[2,4,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,5,5,6,7,8,9,10,11],[0,1,2,3,7,5,6,7,8,9,10,11]]⟩⟩,⟨[2,5],⟨[2,5,10,11],[[0,1,2,3,4,4,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,7,6,7,8,9,10,11]]⟩⟩,⟨[3,4,5],⟨[3,4,5,6,7,8,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩])
  decide +kernel

theorem elevenZeroEndpoint45Profile : HasAtlasProfile (ofRows elevenZeroEndpoint45Order (0 : Fin 13)) 4 1 5 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint45Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint45SourceCategory elevenZeroEndpoint45TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint45Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint45Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint45Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint45Order 0 (by decide +kernel)

theorem elevenZeroEndpoint45Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint45Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint45Order (by decide +kernel)

#print axioms elevenZeroEndpoint45Profile
#print axioms elevenZeroEndpoint45Irreducible
#print axioms elevenZeroEndpoint45Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
