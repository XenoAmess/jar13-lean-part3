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

def elevenZeroEndpoint73Rows : Rows := [4094,0,0,0,0,0,0,0,0,134,280,480,382]

theorem elevenZeroEndpoint73Order : StrictOrder 13 elevenZeroEndpoint73Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint73CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint73Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint73Order 0

def elevenZeroEndpoint73SourceRows : Rows := [254,0,0,0,0,0,0,0,254]

theorem elevenZeroEndpoint73SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint73Order)) 7 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint73Rows) [9,7,8,8] =
      some (9,elevenZeroEndpoint73SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint73Order reduced
  apply (sound 7).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,8],[[0,1,2,3,4,5,6,7,8],[1,1,2,3,4,5,6,7,8],[8,8,2,3,4,5,6,7,8]]⟩,⟨[0,2,8],[[0,1,2,3,4,5,6,7,8],[2,1,2,3,4,5,6,7,8],[8,1,8,3,4,5,6,7,8]]⟩,⟨[0,3,8],[[0,1,2,3,4,5,6,7,8],[3,1,2,3,4,5,6,7,8],[8,1,2,8,4,5,6,7,8]]⟩,⟨[0,4,8],[[0,1,2,3,4,5,6,7,8],[4,1,2,3,4,5,6,7,8],[8,1,2,3,8,5,6,7,8]]⟩,⟨[0,5,8],[[0,1,2,3,4,5,6,7,8],[5,1,2,3,4,5,6,7,8],[8,1,2,3,4,8,6,7,8]]⟩,⟨[0,6,8],[[0,1,2,3,4,5,6,7,8],[6,1,2,3,4,5,6,7,8],[8,1,2,3,4,5,8,7,8]]⟩,⟨[0,7,8],[[0,1,2,3,4,5,6,7,8],[7,1,2,3,4,5,6,7,8],[8,1,2,3,4,5,6,8,8]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,3],⟨[0,1,3,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,4],⟨[0,1,4,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,5],⟨[0,1,5,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,6],⟨[0,1,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,7],⟨[0,1,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,3],⟨[0,2,3,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,4],⟨[0,2,4,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,5],⟨[0,2,5,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,6],⟨[0,2,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[2,7],⟨[0,2,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[3,4],⟨[0,3,4,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[3,5],⟨[0,3,5,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[3,6],⟨[0,3,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[3,7],⟨[0,3,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[4,5],⟨[0,4,5,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[4,6],⟨[0,4,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[4,7],⟨[0,4,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[5,6],⟨[0,5,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[5,7],⟨[0,5,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[6,7],⟨[0,6,7,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5,6,7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint73TargetRows : Rows := [0,0,0,0,0,0,0,0,67,140,240,191]

theorem elevenZeroEndpoint73TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint73CutOrder)) 3 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint73Rows (0 : Fin 13)) [] =
      some (12,elevenZeroEndpoint73TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint73CutOrder reduced
  apply (sound 3).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,2,4,8,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,0,9,10,11],[11,1,2,3,4,5,6,7,11,9,10,11],[11,1,2,3,4,5,6,7,11,2,10,11],[11,1,11,3,4,5,6,7,11,11,10,11],[11,1,11,3,4,5,6,7,11,11,4,11],[11,1,11,3,11,5,6,7,11,11,11,11]]⟩,⟨[1,3,5,8,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,1,9,10,11],[0,11,2,3,4,5,6,7,11,9,10,11],[0,11,2,3,4,5,6,7,11,3,10,11],[0,11,2,11,4,5,6,7,11,11,10,11],[0,11,2,11,4,5,6,7,11,11,5,11],[0,11,2,11,4,11,6,7,11,11,11,11]]⟩,⟨[6,7,8,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,6,9,10,11],[0,1,2,3,4,5,10,7,10,9,10,11],[0,1,2,3,4,5,10,7,10,7,10,11],[0,1,2,3,4,5,7,7,7,7,7,11],[0,1,2,3,4,5,11,11,11,11,11,11]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[2,3],⟨[2,3,9,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,7],⟨[2,7,9,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[3,7],⟨[3,7,9,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩])
  decide +kernel

theorem elevenZeroEndpoint73Profile : HasAtlasProfile (ofRows elevenZeroEndpoint73Order (0 : Fin 13)) 7 1 3 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint73Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint73SourceCategory elevenZeroEndpoint73TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint73Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint73Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint73Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint73Order 0 (by decide +kernel)

theorem elevenZeroEndpoint73Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint73Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint73Order (by decide +kernel)

#print axioms elevenZeroEndpoint73Profile
#print axioms elevenZeroEndpoint73Irreducible
#print axioms elevenZeroEndpoint73Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
