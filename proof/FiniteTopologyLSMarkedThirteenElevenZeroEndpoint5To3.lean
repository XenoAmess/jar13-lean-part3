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

def elevenZeroEndpoint53Rows : Rows := [4094,0,0,0,0,0,0,0,96,160,70,152,1022]

theorem elevenZeroEndpoint53Order : StrictOrder 13 elevenZeroEndpoint53Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint53CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint53Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint53Order 0

def elevenZeroEndpoint53SourceRows : Rows := [62,0,0,0,0,0,62]

theorem elevenZeroEndpoint53SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint53Order)) 5 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint53Rows) [10,6,7,5,6,6] =
      some (7,elevenZeroEndpoint53SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint53Order reduced
  apply (sound 5).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,6],[[0,1,2,3,4,5,6],[1,1,2,3,4,5,6],[6,6,2,3,4,5,6]]⟩,⟨[0,2,6],[[0,1,2,3,4,5,6],[2,1,2,3,4,5,6],[6,1,6,3,4,5,6]]⟩,⟨[0,3,6],[[0,1,2,3,4,5,6],[3,1,2,3,4,5,6],[6,1,2,6,4,5,6]]⟩,⟨[0,4,6],[[0,1,2,3,4,5,6],[4,1,2,3,4,5,6],[6,1,2,3,6,5,6]]⟩,⟨[0,5,6],[[0,1,2,3,4,5,6],[5,1,2,3,4,5,6],[6,1,2,3,4,6,6]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[1,3],⟨[0,1,3,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[1,4],⟨[0,1,4,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[1,5],⟨[0,1,5,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[2,3],⟨[0,2,3,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[2,4],⟨[0,2,4,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[2,5],⟨[0,2,5,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[3,4],⟨[0,3,4,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[3,5],⟨[0,3,5,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[4,5],⟨[0,4,5,6],[[0,1,2,3,4,5,6]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint53TargetRows : Rows := [0,0,0,0,0,0,19,44,63]

theorem elevenZeroEndpoint53TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint53CutOrder)) 3 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint53Rows (0 : Fin 13)) [7,4,6] =
      some (9,elevenZeroEndpoint53TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint53CutOrder reduced
  apply (sound 3).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,2,6,7,8],[[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,0,7,8],[8,1,2,3,4,5,8,7,8],[8,1,2,3,4,5,8,2,8],[8,1,8,3,4,5,8,8,8]]⟩,⟨[1,3,6,7,8],[[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,1,7,8],[0,8,2,3,4,5,8,7,8],[0,8,2,3,4,5,8,3,8],[0,8,2,8,4,5,8,8,8]]⟩,⟨[4,5,6,7,8],[[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,5,4,7,8],[0,1,2,3,8,5,8,7,8],[0,1,2,3,8,5,8,5,8],[0,1,2,3,8,8,8,8,8]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[0,1],⟨[0,1,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[0,4],⟨[0,4,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩,⟨[1,4],⟨[1,4,6,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩])
  decide +kernel

theorem elevenZeroEndpoint53Profile : HasAtlasProfile (ofRows elevenZeroEndpoint53Order (0 : Fin 13)) 5 1 3 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint53Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint53SourceCategory elevenZeroEndpoint53TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint53Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint53Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint53Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint53Order 0 (by decide +kernel)

theorem elevenZeroEndpoint53Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint53Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint53Order (by decide +kernel)

#print axioms elevenZeroEndpoint53Profile
#print axioms elevenZeroEndpoint53Irreducible
#print axioms elevenZeroEndpoint53Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
