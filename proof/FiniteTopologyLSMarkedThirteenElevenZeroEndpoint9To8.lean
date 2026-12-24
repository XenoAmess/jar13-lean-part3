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

def elevenZeroEndpoint98Rows : Rows := [4094,0,0,0,0,0,0,0,0,0,514,1020,1022]

theorem elevenZeroEndpoint98Order : StrictOrder 13 elevenZeroEndpoint98Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint98CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint98Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint98Order 0

def elevenZeroEndpoint98SourceRows : Rows := [1022,0,0,0,0,0,0,0,0,0,1022]

theorem elevenZeroEndpoint98SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint98Order)) 9 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint98Rows) [10,10] =
      some (11,elevenZeroEndpoint98SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint98Order reduced
  apply (sound 9).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,10],[[0,1,2,3,4,5,6,7,8,9,10],[1,1,2,3,4,5,6,7,8,9,10],[10,10,2,3,4,5,6,7,8,9,10]]⟩,⟨[0,2,10],[[0,1,2,3,4,5,6,7,8,9,10],[2,1,2,3,4,5,6,7,8,9,10],[10,1,10,3,4,5,6,7,8,9,10]]⟩,⟨[0,3,10],[[0,1,2,3,4,5,6,7,8,9,10],[3,1,2,3,4,5,6,7,8,9,10],[10,1,2,10,4,5,6,7,8,9,10]]⟩,⟨[0,4,10],[[0,1,2,3,4,5,6,7,8,9,10],[4,1,2,3,4,5,6,7,8,9,10],[10,1,2,3,10,5,6,7,8,9,10]]⟩,⟨[0,5,10],[[0,1,2,3,4,5,6,7,8,9,10],[5,1,2,3,4,5,6,7,8,9,10],[10,1,2,3,4,10,6,7,8,9,10]]⟩,⟨[0,6,10],[[0,1,2,3,4,5,6,7,8,9,10],[6,1,2,3,4,5,6,7,8,9,10],[10,1,2,3,4,5,10,7,8,9,10]]⟩,⟨[0,7,10],[[0,1,2,3,4,5,6,7,8,9,10],[7,1,2,3,4,5,6,7,8,9,10],[10,1,2,3,4,5,6,10,8,9,10]]⟩,⟨[0,8,10],[[0,1,2,3,4,5,6,7,8,9,10],[8,1,2,3,4,5,6,7,8,9,10],[10,1,2,3,4,5,6,7,10,9,10]]⟩,⟨[0,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[9,1,2,3,4,5,6,7,8,9,10],[10,1,2,3,4,5,6,7,8,10,10]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,3],⟨[0,1,3,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,4],⟨[0,1,4,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,5],⟨[0,1,5,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,6],⟨[0,1,6,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,7],⟨[0,1,7,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,8],⟨[0,1,8,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,9],⟨[0,1,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,3],⟨[0,2,3,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,4],⟨[0,2,4,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,5],⟨[0,2,5,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,6],⟨[0,2,6,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,7],⟨[0,2,7,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,8],⟨[0,2,8,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[2,9],⟨[0,2,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[3,4],⟨[0,3,4,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[3,5],⟨[0,3,5,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[3,6],⟨[0,3,6,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[3,7],⟨[0,3,7,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[3,8],⟨[0,3,8,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[3,9],⟨[0,3,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[4,5],⟨[0,4,5,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[4,6],⟨[0,4,6,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[4,7],⟨[0,4,7,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[4,8],⟨[0,4,8,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[4,9],⟨[0,4,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[5,6],⟨[0,5,6,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[5,7],⟨[0,5,7,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[5,8],⟨[0,5,8,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[5,9],⟨[0,5,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[6,7],⟨[0,6,7,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[6,8],⟨[0,6,8,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[6,9],⟨[0,6,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[7,8],⟨[0,7,8,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[7,9],⟨[0,7,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[8,9],⟨[0,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5,6,7,8,9] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint98TargetRows : Rows := [0,0,0,0,0,0,0,0,0,257,510,511]

theorem elevenZeroEndpoint98TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint98CutOrder)) 8 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint98Rows (0 : Fin 13)) [] =
      some (12,elevenZeroEndpoint98TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint98CutOrder reduced
  apply (sound 8).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,1,11],[11,11,2,3,4,5,6,7,8,11,11,11]]⟩,⟨[0,2,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,2,11],[11,1,11,3,4,5,6,7,8,11,11,11]]⟩,⟨[0,3,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,3,11],[11,1,2,11,4,5,6,7,8,11,11,11]]⟩,⟨[0,4,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,4,11],[11,1,2,3,11,5,6,7,8,11,11,11]]⟩,⟨[0,5,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,5,11],[11,1,2,3,4,11,6,7,8,11,11,11]]⟩,⟨[0,6,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,6,11],[11,1,2,3,4,5,11,7,8,11,11,11]]⟩,⟨[0,7,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,7,11],[11,1,2,3,4,5,6,11,8,11,11,11]]⟩,⟨[8,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,8,10,11],[0,1,2,3,4,5,6,7,8,8,8,11],[0,1,2,3,4,5,6,7,11,11,11,11]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[1,2,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,3],⟨[1,3,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,4],⟨[1,4,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,5],⟨[1,5,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,6],⟨[1,6,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,7],⟨[1,7,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,8],⟨[1,8,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,3],⟨[2,3,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,4],⟨[2,4,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,5],⟨[2,5,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,6],⟨[2,6,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,7],⟨[2,7,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,8],⟨[2,8,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[3,4],⟨[3,4,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[3,5],⟨[3,5,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[3,6],⟨[3,6,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[3,7],⟨[3,7,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[3,8],⟨[3,8,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[4,5],⟨[4,5,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[4,6],⟨[4,6,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[4,7],⟨[4,7,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[4,8],⟨[4,8,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[5,6],⟨[5,6,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[5,7],⟨[5,7,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[5,8],⟨[5,8,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[6,7],⟨[6,7,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[6,8],⟨[6,8,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[7,8],⟨[7,8,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5,6,7,8] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem elevenZeroEndpoint98Profile : HasAtlasProfile (ofRows elevenZeroEndpoint98Order (0 : Fin 13)) 9 1 8 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint98Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint98SourceCategory elevenZeroEndpoint98TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint98Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint98Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint98Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint98Order 0 (by decide +kernel)

theorem elevenZeroEndpoint98Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint98Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint98Order (by decide +kernel)

#print axioms elevenZeroEndpoint98Profile
#print axioms elevenZeroEndpoint98Irreducible
#print axioms elevenZeroEndpoint98Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
