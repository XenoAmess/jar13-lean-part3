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

def elevenZeroEndpoint65Rows : Rows := [4094,0,0,0,0,0,0,0,192,192,962,764,510]

theorem elevenZeroEndpoint65Order : StrictOrder 13 elevenZeroEndpoint65Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint65CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint65Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint65Order 0

def elevenZeroEndpoint65SourceRows : Rows := [126,0,0,0,0,0,0,126]

theorem elevenZeroEndpoint65SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint65Order)) 6 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint65Rows) [10,9,9,6,6] =
      some (8,elevenZeroEndpoint65SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint65Order reduced
  apply (sound 6).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,7],[[0,1,2,3,4,5,6,7],[1,1,2,3,4,5,6,7],[7,7,2,3,4,5,6,7]]⟩,⟨[0,2,7],[[0,1,2,3,4,5,6,7],[2,1,2,3,4,5,6,7],[7,1,7,3,4,5,6,7]]⟩,⟨[0,3,7],[[0,1,2,3,4,5,6,7],[3,1,2,3,4,5,6,7],[7,1,2,7,4,5,6,7]]⟩,⟨[0,4,7],[[0,1,2,3,4,5,6,7],[4,1,2,3,4,5,6,7],[7,1,2,3,7,5,6,7]]⟩,⟨[0,5,7],[[0,1,2,3,4,5,6,7],[5,1,2,3,4,5,6,7],[7,1,2,3,4,7,6,7]]⟩,⟨[0,6,7],[[0,1,2,3,4,5,6,7],[6,1,2,3,4,5,6,7],[7,1,2,3,4,5,7,7]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,3],⟨[0,1,3,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,4],⟨[0,1,4,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,5],⟨[0,1,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[1,6],⟨[0,1,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,3],⟨[0,2,3,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,4],⟨[0,2,4,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,5],⟨[0,2,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[2,6],⟨[0,2,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[3,4],⟨[0,3,4,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[3,5],⟨[0,3,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[3,6],⟨[0,3,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[4,5],⟨[0,4,5,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[4,6],⟨[0,4,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩,⟨[5,6],⟨[0,5,6,7],[[0,1,2,3,4,5,6,7]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5,6] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def elevenZeroEndpoint65TargetRows : Rows := [0,0,0,0,0,0,0,96,96,481,382,255]

theorem elevenZeroEndpoint65TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint65CutOrder)) 5 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint65Rows (0 : Fin 13)) [] =
      some (12,elevenZeroEndpoint65TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint65CutOrder reduced
  apply (sound 5).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,1,11],[11,11,2,3,4,5,6,7,8,11,11,11]]⟩,⟨[0,2,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,2,11],[11,1,11,3,4,5,6,7,8,11,11,11]]⟩,⟨[0,3,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,3,11],[11,1,2,11,4,5,6,7,8,11,11,11]]⟩,⟨[0,4,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11],[11,1,2,3,4,5,6,7,8,11,4,11],[11,1,2,3,11,5,6,7,8,11,11,11]]⟩,⟨[5,6,7,8,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,9,8,11],[0,1,2,3,4,5,6,7,9,9,9,11],[0,1,2,3,4,7,6,7,9,9,9,11],[0,1,2,3,4,7,7,7,9,9,9,11],[0,1,2,3,4,7,7,7,7,7,7,11],[0,1,2,3,4,11,11,11,11,11,11,11]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[1,2,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,3],⟨[1,3,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,4],⟨[1,4,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,5],⟨[1,5,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,3],⟨[2,3,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,4],⟨[2,4,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,5],⟨[2,5,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[3,4],⟨[3,4,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[3,5],⟨[3,5,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[4,5],⟨[4,5,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [1,2,3,4,5] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem elevenZeroEndpoint65Profile : HasAtlasProfile (ofRows elevenZeroEndpoint65Order (0 : Fin 13)) 6 1 5 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint65Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint65SourceCategory elevenZeroEndpoint65TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint65Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint65Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint65Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint65Order 0 (by decide +kernel)

theorem elevenZeroEndpoint65Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint65Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint65Order (by decide +kernel)

#print axioms elevenZeroEndpoint65Profile
#print axioms elevenZeroEndpoint65Irreducible
#print axioms elevenZeroEndpoint65Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
