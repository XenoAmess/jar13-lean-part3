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

def elevenZeroEndpoint43Rows : Rows := [4094,0,0,0,0,0,40,48,48,432,250,380,958]

theorem elevenZeroEndpoint43Order : StrictOrder 13 elevenZeroEndpoint43Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint43CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint43Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint43Order 0

def elevenZeroEndpoint43SourceRows : Rows := [30,0,0,0,0,30]

theorem elevenZeroEndpoint43SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint43Order)) 4 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint43Rows) [10,6,6,4,4,5,5] =
      some (6,elevenZeroEndpoint43SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint43Order reduced
  apply (sound 4).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,5],[[0,1,2,3,4,5],[1,1,2,3,4,5],[5,5,2,3,4,5]]⟩,⟨[0,2,5],[[0,1,2,3,4,5],[2,1,2,3,4,5],[5,1,5,3,4,5]]⟩,⟨[0,3,5],[[0,1,2,3,4,5],[3,1,2,3,4,5],[5,1,2,5,4,5]]⟩,⟨[0,4,5],[[0,1,2,3,4,5],[4,1,2,3,4,5],[5,1,2,3,5,5]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,5],[[0,1,2,3,4,5]]⟩⟩,⟨[1,3],⟨[0,1,3,5],[[0,1,2,3,4,5]]⟩⟩,⟨[1,4],⟨[0,1,4,5],[[0,1,2,3,4,5]]⟩⟩,⟨[2,3],⟨[0,2,3,5],[[0,1,2,3,4,5]]⟩⟩,⟨[2,4],⟨[0,2,4,5],[[0,1,2,3,4,5]]⟩⟩,⟨[3,4],⟨[0,3,4,5],[[0,1,2,3,4,5]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint43TargetRows : Rows := [0,0,0,0,0,20,24,24,125,190,223]

theorem elevenZeroEndpoint43TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint43CutOrder)) 3 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint43Rows (0 : Fin 13)) [8] =
      some (11,elevenZeroEndpoint43TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint43CutOrder reduced
  apply (sound 3).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,0,9,10],[10,1,2,3,4,5,6,7,10,9,10],[10,1,2,3,4,5,6,7,10,1,10],[10,10,2,3,4,5,6,7,10,10,10]]⟩,⟨[2,5,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,2,6,7,8,9,10],[0,1,2,3,4,2,6,7,2,9,10],[0,1,2,3,4,2,6,7,2,2,10],[0,1,10,3,4,10,6,7,10,10,10]]⟩,⟨[3,4,5,6,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,4,6,7,8,9,10],[0,1,2,3,4,4,6,7,6,9,10],[0,1,2,3,4,4,10,7,10,9,10],[0,1,2,7,4,4,10,7,10,9,10],[0,1,2,7,7,7,10,7,10,9,10],[0,1,2,7,7,7,10,7,10,7,10],[0,1,2,10,10,10,10,10,10,10,10]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[0,2],⟨[0,2,8,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[0,3],⟨[0,3,8,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,4,4,5,6,7,8,9,10],[0,1,2,6,4,5,6,7,8,9,10]]⟩⟩,⟨[2,3],⟨[2,3,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩])
  decide +kernel

theorem elevenZeroEndpoint43Profile : HasAtlasProfile (ofRows elevenZeroEndpoint43Order (0 : Fin 13)) 4 1 3 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint43Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint43SourceCategory elevenZeroEndpoint43TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint43Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint43Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint43Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint43Order 0 (by decide +kernel)

theorem elevenZeroEndpoint43Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint43Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint43Order (by decide +kernel)

#print axioms elevenZeroEndpoint43Profile
#print axioms elevenZeroEndpoint43Irreducible
#print axioms elevenZeroEndpoint43Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
