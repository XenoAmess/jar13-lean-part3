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

def elevenZeroEndpoint34Rows : Rows := [4094,0,0,0,0,0,40,48,40,48,830,1016,254]

theorem elevenZeroEndpoint34Order : StrictOrder 13 elevenZeroEndpoint34Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint34CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint34Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint34Order 0

def elevenZeroEndpoint34SourceRows : Rows := [14,0,0,0,14]

theorem elevenZeroEndpoint34SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint34Order)) 3 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint34Rows) [10,8,3,5,6,3,3,4] =
      some (5,elevenZeroEndpoint34SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint34Order reduced
  apply (sound 3).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,4],[[0,1,2,3,4],[1,1,2,3,4],[4,4,2,3,4]]⟩,⟨[0,2,4],[[0,1,2,3,4],[2,1,2,3,4],[4,1,4,3,4]]⟩,⟨[0,3,4],[[0,1,2,3,4],[3,1,2,3,4],[4,1,2,4,4]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,4],[[0,1,2,3,4]]⟩⟩,⟨[1,3],⟨[0,1,3,4],[[0,1,2,3,4]]⟩⟩,⟨[2,3],⟨[0,2,3,4],[[0,1,2,3,4]]⟩⟩])
  decide +kernel

def elevenZeroEndpoint34TargetRows : Rows := [0,0,0,0,0,20,24,20,24,415,508,127]

theorem elevenZeroEndpoint34TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint34CutOrder)) 4 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint34Rows (0 : Fin 13)) [] =
      some (12,elevenZeroEndpoint34TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint34CutOrder reduced
  apply (sound 4).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,9,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,0,10,11],[11,1,2,3,4,5,6,7,8,11,10,11]]⟩,⟨[1,9,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,6,7,8,1,10,11],[0,11,2,3,4,5,6,7,8,11,10,11]]⟩,⟨[2,4,5,6,7,8,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,5,4,7,8,9,10,11],[0,1,2,3,4,5,4,7,4,9,10,11],[0,1,2,3,4,5,4,7,4,7,10,11],[0,1,2,3,4,5,4,10,4,10,10,11],[0,1,5,3,4,5,4,10,4,10,10,11],[0,1,5,3,5,5,5,10,5,10,10,11],[0,1,5,3,5,5,5,5,5,5,5,11],[0,1,11,3,11,11,11,11,11,11,11,11]]⟩,⟨[3,4,5,6,7,8,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11],[0,1,2,3,4,4,6,7,8,9,10,11],[0,1,2,3,4,4,6,4,8,9,10,11],[0,1,2,3,4,4,6,4,8,8,10,11],[0,1,2,3,4,4,6,4,10,10,10,11],[0,1,2,6,4,4,6,4,10,10,10,11],[0,1,2,6,6,6,6,6,10,10,10,11],[0,1,2,6,6,6,6,6,6,6,6,11],[0,1,2,11,11,11,11,11,11,11,11,11]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[0,1],⟨[0,1,9,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[0,2],⟨[0,2,9,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[0,3],⟨[0,3,9,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,2],⟨[1,2,9,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[1,3],⟨[1,3,9,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩,⟨[2,3],⟨[2,3,9,10,11],[[0,1,2,3,4,5,6,7,8,9,10,11]]⟩⟩])
  exact OrdinaryTwoObstructionChart.checkCoverObstruction_of_trappedClique [0,1,2,3] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem elevenZeroEndpoint34Profile : HasAtlasProfile (ofRows elevenZeroEndpoint34Order (0 : Fin 13)) 3 1 4 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint34Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint34SourceCategory elevenZeroEndpoint34TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint34Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint34Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint34Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint34Order 0 (by decide +kernel)

theorem elevenZeroEndpoint34Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint34Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint34Order (by decide +kernel)

#print axioms elevenZeroEndpoint34Profile
#print axioms elevenZeroEndpoint34Irreducible
#print axioms elevenZeroEndpoint34Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
