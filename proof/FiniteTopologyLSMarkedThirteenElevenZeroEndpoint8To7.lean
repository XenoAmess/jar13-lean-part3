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

def elevenZeroEndpoint87Rows : Rows := [4094,0,0,0,0,0,0,0,0,0,514,1020,510]

theorem elevenZeroEndpoint87Order : StrictOrder 13 elevenZeroEndpoint87Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint87CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint87Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint87Order 0

def elevenZeroEndpoint87SourceRows : Rows := [510,0,0,0,0,0,0,0,0,510]

theorem elevenZeroEndpoint87SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint87Order)) 8 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint87Rows) [10,9,9] =
      some (10,elevenZeroEndpoint87SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint87Order reduced
  apply (sound 8).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,9],[[0,1,2,3,4,5,6,7,8,9],[1,1,2,3,4,5,6,7,8,9],[9,9,2,3,4,5,6,7,8,9]]⟩,⟨[0,2,9],[[0,1,2,3,4,5,6,7,8,9],[2,1,2,3,4,5,6,7,8,9],[9,1,9,3,4,5,6,7,8,9]]⟩,⟨[0,3,9],[[0,1,2,3,4,5,6,7,8,9],[3,1,2,3,4,5,6,7,8,9],[9,1,2,9,4,5,6,7,8,9]]⟩,⟨[0,4,9],[[0,1,2,3,4,5,6,7,8,9],[4,1,2,3,4,5,6,7,8,9],[9,1,2,3,9,5,6,7,8,9]]⟩,⟨[0,5,9],[[0,1,2,3,4,5,6,7,8,9],[5,1,2,3,4,5,6,7,8,9],[9,1,2,3,4,9,6,7,8,9]]⟩,⟨[0,6,9],[[0,1,2,3,4,5,6,7,8,9],[6,1,2,3,4,5,6,7,8,9],[9,1,2,3,4,5,9,7,8,9]]⟩,⟨[0,7,9],[[0,1,2,3,4,5,6,7,8,9],[7,1,2,3,4,5,6,7,8,9],[9,1,2,3,4,5,6,9,8,9]]⟩,⟨[0,8,9],[[0,1,2,3,4,5,6,7,8,9],[8,1,2,3,4,5,6,7,8,9],[9,1,2,3,4,5,6,7,9,9]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[1,3],⟨[0,1,3,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[1,4],⟨[0,1,4,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[1,5],⟨[0,1,5,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[1,6],⟨[0,1,6,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[1,7],⟨[0,1,7,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[1,8],⟨[0,1,8,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[2,3],⟨[0,2,3,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[2,4],⟨[0,2,4,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[2,5],⟨[0,2,5,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[2,6],⟨[0,2,6,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[2,7],⟨[0,2,7,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[2,8],⟨[0,2,8,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[3,4],⟨[0,3,4,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[3,5],⟨[0,3,5,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[3,6],⟨[0,3,6,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[3,7],⟨[0,3,7,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[3,8],⟨[0,3,8,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[4,5],⟨[0,4,5,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[4,6],⟨[0,4,6,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[4,7],⟨[0,4,7,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[4,8],⟨[0,4,8,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[5,6],⟨[0,5,6,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[5,7],⟨[0,5,7,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[5,8],⟨[0,5,8,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[6,7],⟨[0,6,7,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[6,8],⟨[0,6,8,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩,⟨[7,8],⟨[0,7,8,9],[[0,1,2,3,4,5,6,7,8,9]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5,6,7,8] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint87TargetRows : Rows := [0,0,0,0,0,0,0,0,0,257,510,255]

theorem elevenZeroEndpoint87TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint87CutOrder)) 7 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint87Rows (0 : Fin 13)) [] =
      some (12,elevenZeroEndpoint87TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint87CutOrder reduced
  apply (sound 7).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,1,11],[11,11,2,3,4,5,6,7,8,11,11,11]]⟩,⟨[0,2,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,2,11],[11,1,11,3,4,5,6,7,8,11,11,11]]⟩,⟨[0,3,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,3,11],[11,1,2,11,4,5,6,7,8,11,11,11]]⟩,⟨[0,4,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,4,11],[11,1,2,3,11,5,6,7,8,11,11,11]]⟩,⟨[0,5,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,5,11],[11,1,2,3,4,11,6,7,8,11,11,11]]⟩,⟨[0,6,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,6,11],[11,1,2,3,4,5,11,7,8,11,11,11]]⟩,⟨[7,8,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,8,10,11],[0,1,2,3,4,5,6,7,10,10,10,11],[0,1,2,3,4,5,6,7,7,7,7,11],[0,1,2,3,4,5,6,11,11,11,11,11]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[1,2,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,3],⟨[1,3,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,4],⟨[1,4,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,5],⟨[1,5,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,6],⟨[1,6,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,7],⟨[1,7,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,3],⟨[2,3,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,4],⟨[2,4,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,5],⟨[2,5,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,6],⟨[2,6,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,7],⟨[2,7,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[3,4],⟨[3,4,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[3,5],⟨[3,5,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[3,6],⟨[3,6,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[3,7],⟨[3,7,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[4,5],⟨[4,5,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[4,6],⟨[4,6,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[4,7],⟨[4,7,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[5,6],⟨[5,6,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[5,7],⟨[5,7,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[6,7],⟨[6,7,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5,6,7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem elevenZeroEndpoint87Profile : HasAtlasProfile (ofRows elevenZeroEndpoint87Order (0 : Fin 13)) 8 1 7 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint87Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint87SourceCategory elevenZeroEndpoint87TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint87Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint87Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint87Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint87Order 0 (by decide +kernel)

theorem elevenZeroEndpoint87Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint87Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint87Order (by decide +kernel)

#print axioms elevenZeroEndpoint87Profile
#print axioms elevenZeroEndpoint87Irreducible
#print axioms elevenZeroEndpoint87Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
