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

def elevenZeroEndpoint62Rows : Rows := [4094,0,0,0,0,0,0,10,20,40,80,96,126]

theorem elevenZeroEndpoint62Order : StrictOrder 13 elevenZeroEndpoint62Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint62CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint62Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint62Order 0

def elevenZeroEndpoint62SourceRows : Rows := [126,0,0,0,0,0,0,126]

theorem elevenZeroEndpoint62SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint62Order)) 6 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint62Rows) [7,7,7,7,7] =
      some (8,elevenZeroEndpoint62SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint62Order reduced
  apply (sound 6).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,7],[[0,1,2,3,4,5,6,7],[1,1,2,3,4,5,6,7],[7,7,2,3,4,5,6,7]]⟩,⟨[0,2,7],[[0,1,2,3,4,5,6,7],[2,1,2,3,4,5,6,7],[7,1,7,3,4,5,6,7]]⟩,⟨[0,3,7],[[0,1,2,3,4,5,6,7],[3,1,2,3,4,5,6,7],[7,1,2,7,4,5,6,7]]⟩,⟨[0,4,7],[[0,1,2,3,4,5,6,7],[4,1,2,3,4,5,6,7],[7,1,2,3,7,5,6,7]]⟩,⟨[0,5,7],[[0,1,2,3,4,5,6,7],[5,1,2,3,4,5,6,7],[7,1,2,3,4,7,6,7]]⟩,⟨[0,6,7],[[0,1,2,3,4,5,6,7],[6,1,2,3,4,5,6,7],[7,1,2,3,4,5,7,7]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,3],⟨[0,1,3,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,4],⟨[0,1,4,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,5],⟨[0,1,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,6],⟨[0,1,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,3],⟨[0,2,3,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,4],⟨[0,2,4,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,5],⟨[0,2,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,6],⟨[0,2,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[3,4],⟨[0,3,4,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[3,5],⟨[0,3,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[3,6],⟨[0,3,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[4,5],⟨[0,4,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[4,6],⟨[0,4,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[5,6],⟨[0,5,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5,6] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint62TargetRows : Rows := [0,0,0,0,0,0,5,10,20,40,48,63]

theorem elevenZeroEndpoint62TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint62CutOrder)) 2 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint62Rows (0 : Fin 13)) [] =
      some (12,elevenZeroEndpoint62TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint62CutOrder reduced
  apply (sound 2).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,3,4,6,7,8,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,0,7,8,9,10,11],[11,1,2,3,4,5,11,7,8,9,10,11],[11,1,2,3,4,5,11,3,8,9,10,11],[11,1,2,3,4,5,11,3,4,9,10,11],[11,1,2,3,4,5,11,3,4,3,10,11],[11,1,2,11,4,5,11,11,4,11,10,11],[11,1,2,11,4,5,11,11,4,11,4,11],[11,1,2,11,11,5,11,11,11,11,11,11]]⟩,⟨[1,2,5,6,7,8,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,2,7,8,9,10,11],[0,1,2,3,4,5,2,1,8,9,10,11],[0,11,2,3,4,5,2,11,8,9,10,11],[0,11,2,3,4,5,2,11,2,9,10,11],[0,11,11,3,4,5,11,11,11,9,10,11],[0,11,11,3,4,5,11,11,11,5,10,11],[0,11,11,3,4,5,11,11,11,5,5,11],[0,11,11,3,4,11,11,11,11,11,11,11]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[0,2],⟨[0,2,6,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩])
  decide +kernel

theorem elevenZeroEndpoint62Profile : HasAtlasProfile (ofRows elevenZeroEndpoint62Order (0 : Fin 13)) 6 1 2 0 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint62Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint62SourceCategory elevenZeroEndpoint62TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint62Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint62Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint62Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint62Order 0 (by decide +kernel)

theorem elevenZeroEndpoint62Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint62Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint62Order (by decide +kernel)

#print axioms elevenZeroEndpoint62Profile
#print axioms elevenZeroEndpoint62Irreducible
#print axioms elevenZeroEndpoint62Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
