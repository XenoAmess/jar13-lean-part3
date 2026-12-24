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

def elevenZeroEndpoint52Rows : Rows := [4094,0,0,0,0,0,0,10,20,40,80,96,1150]

theorem elevenZeroEndpoint52Order : StrictOrder 13 elevenZeroEndpoint52Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint52CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint52Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint52Order 0

def elevenZeroEndpoint52SourceRows : Rows := [62,0,0,0,0,0,62]

theorem elevenZeroEndpoint52SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint52Order)) 5 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint52Rows) [7,7,4,6,6,6] =
      some (7,elevenZeroEndpoint52SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint52Order reduced
  apply (sound 5).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,6],[[0,1,2,3,4,5,6],[1,1,2,3,4,5,6],[6,6,2,3,4,5,6]]⟩,⟨[0,2,6],[[0,1,2,3,4,5,6],[2,1,2,3,4,5,6],[6,1,6,3,4,5,6]]⟩,⟨[0,3,6],[[0,1,2,3,4,5,6],[3,1,2,3,4,5,6],[6,1,2,6,4,5,6]]⟩,⟨[0,4,6],[[0,1,2,3,4,5,6],[4,1,2,3,4,5,6],[6,1,2,3,6,5,6]]⟩,⟨[0,5,6],[[0,1,2,3,4,5,6],[5,1,2,3,4,5,6],[6,1,2,3,4,6,6]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[1,3],⟨[0,1,3,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[1,4],⟨[0,1,4,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[1,5],⟨[0,1,5,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[2,3],⟨[0,2,3,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[2,4],⟨[0,2,4,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[2,5],⟨[0,2,5,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[3,4],⟨[0,3,4,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[3,5],⟨[0,3,5,6],[[0,1,2,3,4,5,6]]⟩⟩,⟨[4,5],⟨[0,4,5,6],[[0,1,2,3,4,5,6]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint52TargetRows : Rows := [0,0,0,0,0,0,5,10,20,48,63]

theorem elevenZeroEndpoint52TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint52CutOrder)) 2 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint52Rows (0 : Fin 13)) [9] =
      some (11,elevenZeroEndpoint52TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint52CutOrder reduced
  apply (sound 2).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,4,6,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,0,7,8,9,10],[10,1,2,3,4,5,10,7,8,9,10],[10,1,2,3,4,5,10,1,8,9,10],[10,10,2,3,4,5,10,10,8,9,10],[10,10,2,3,4,5,10,10,4,9,10],[10,10,2,3,4,5,10,10,4,4,10],[10,10,2,3,10,5,10,10,10,10,10]]⟩,⟨[2,3,5,6,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,2,7,8,9,10],[0,1,2,3,4,5,2,3,8,9,10],[0,1,2,10,4,5,2,10,8,9,10],[0,1,2,10,4,5,2,10,2,9,10],[0,1,10,10,4,5,10,10,10,9,10],[0,1,10,10,4,5,10,10,10,5,10],[0,1,10,10,4,10,10,10,10,10,10]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[0,2],⟨[0,2,6,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩])
  decide +kernel

theorem elevenZeroEndpoint52Profile : HasAtlasProfile (ofRows elevenZeroEndpoint52Order (0 : Fin 13)) 5 1 2 0 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint52Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint52SourceCategory elevenZeroEndpoint52TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint52Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint52Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint52Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint52Order 0 (by decide +kernel)

theorem elevenZeroEndpoint52Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint52Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint52Order (by decide +kernel)

#print axioms elevenZeroEndpoint52Profile
#print axioms elevenZeroEndpoint52Irreducible
#print axioms elevenZeroEndpoint52Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
