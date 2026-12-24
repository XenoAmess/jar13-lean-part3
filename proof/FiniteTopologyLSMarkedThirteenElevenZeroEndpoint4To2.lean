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

def elevenZeroEndpoint42Rows : Rows := [4094,0,0,0,0,0,0,10,20,40,80,96,3198]

theorem elevenZeroEndpoint42Order : StrictOrder 13 elevenZeroEndpoint42Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint42CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint42Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint42Order 0

def elevenZeroEndpoint42SourceRows : Rows := [30,0,0,0,0,30]

theorem elevenZeroEndpoint42SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint42Order)) 4 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint42Rows) [7,7,4,6,4,5,4] =
      some (6,elevenZeroEndpoint42SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint42Order reduced
  apply (sound 4).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,5],[[0,1,2,3,4,5],[1,1,2,3,4,5],[5,5,2,3,4,5]]⟩,⟨[0,2,5],[[0,1,2,3,4,5],[2,1,2,3,4,5],[5,1,5,3,4,5]]⟩,⟨[0,3,5],[[0,1,2,3,4,5],[3,1,2,3,4,5],[5,1,2,5,4,5]]⟩,⟨[0,4,5],[[0,1,2,3,4,5],[4,1,2,3,4,5],[5,1,2,3,5,5]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,5],[[0,1,2,3,4,5]]⟩⟩,⟨[1,3],⟨[0,1,3,5],[[0,1,2,3,4,5]]⟩⟩,⟨[1,4],⟨[0,1,4,5],[[0,1,2,3,4,5]]⟩⟩,⟨[2,3],⟨[0,2,3,5],[[0,1,2,3,4,5]]⟩⟩,⟨[2,4],⟨[0,2,4,5],[[0,1,2,3,4,5]]⟩⟩,⟨[3,4],⟨[0,3,4,5],[[0,1,2,3,4,5]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint42TargetRows : Rows := [0,0,0,0,0,5,10,20,31]

theorem elevenZeroEndpoint42TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint42CutOrder)) 2 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint42Rows (0 : Fin 13)) [9,5,8] =
      some (9,elevenZeroEndpoint42TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint42CutOrder reduced
  apply (sound 2).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[1,2,5,6,7,8],[[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,2,6,7,8],[0,1,2,3,4,2,1,7,8],[0,8,2,3,4,2,8,7,8],[0,8,2,3,4,2,8,2,8],[0,8,8,3,4,8,8,8,8]]⟩,⟨[0,3,4,5,6,7,8],[[0,1,2,3,4,5,6,7,8],[0,1,2,3,4,0,6,7,8],[8,1,2,3,4,8,6,7,8],[8,1,2,3,4,8,3,7,8],[8,1,2,8,4,8,8,7,8],[8,1,2,8,4,8,8,4,8],[8,1,2,8,8,8,8,8,8]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[0,2],⟨[0,2,5,8],[[0,1,2,3,4,5,6,7,8]]⟩⟩])
  decide +kernel

theorem elevenZeroEndpoint42Profile : HasAtlasProfile (ofRows elevenZeroEndpoint42Order (0 : Fin 13)) 4 1 2 0 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint42Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint42SourceCategory elevenZeroEndpoint42TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint42Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint42Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint42Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint42Order 0 (by decide +kernel)

theorem elevenZeroEndpoint42Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint42Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint42Order (by decide +kernel)

#print axioms elevenZeroEndpoint42Profile
#print axioms elevenZeroEndpoint42Irreducible
#print axioms elevenZeroEndpoint42Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
