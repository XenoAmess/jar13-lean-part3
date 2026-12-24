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

def elevenZeroEndpoint32Rows : Rows := [4094,0,0,0,0,0,0,10,20,40,80,96,3710]

theorem elevenZeroEndpoint32Order : StrictOrder 13 elevenZeroEndpoint32Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint32CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint32Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint32Order 0

def elevenZeroEndpoint32SourceRows : Rows := [14,0,0,0,14]

theorem elevenZeroEndpoint32SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint32Order)) 3 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint32Rows) [7,3,6,3,5,3,4,3] =
      some (5,elevenZeroEndpoint32SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint32Order reduced
  apply (sound 3).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,4],[[0,1,2,3,4],[1,1,2,3,4],[4,4,2,3,4]]⟩,⟨[0,2,4],[[0,1,2,3,4],[2,1,2,3,4],[4,1,4,3,4]]⟩,⟨[0,3,4],[[0,1,2,3,4],[3,1,2,3,4],[4,1,2,4,4]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,4],[[0,1,2,3,4]]⟩⟩,⟨[1,3],⟨[0,1,3,4],[[0,1,2,3,4]]⟩⟩,⟨[2,3],⟨[0,2,3,4],[[0,1,2,3,4]]⟩⟩])
  decide +kernel

def elevenZeroEndpoint32TargetRows : Rows := [0,0,0,0,5,10,15]

theorem elevenZeroEndpoint32TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint32CutOrder)) 2 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint32Rows (0 : Fin 13)) [8,4,7,4,6] =
      some (7,elevenZeroEndpoint32TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint32CutOrder reduced
  apply (sound 2).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,4,5,6],[[0,1,2,3,4,5,6],[0,1,2,3,0,5,6],[6,1,2,3,6,5,6],[6,1,2,3,6,1,6],[6,6,2,3,6,6,6]]⟩,⟨[2,3,4,5,6],[[0,1,2,3,4,5,6],[0,1,2,3,2,5,6],[0,1,6,3,6,5,6],[0,1,6,3,6,3,6],[0,1,6,6,6,6,6]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[0,2],⟨[0,2,4,6],[[0,1,2,3,4,5,6]]⟩⟩])
  decide +kernel

theorem elevenZeroEndpoint32Profile : HasAtlasProfile (ofRows elevenZeroEndpoint32Order (0 : Fin 13)) 3 1 2 0 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint32Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint32SourceCategory elevenZeroEndpoint32TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint32Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint32Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint32Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint32Order 0 (by decide +kernel)

theorem elevenZeroEndpoint32Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint32Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint32Order (by decide +kernel)

#print axioms elevenZeroEndpoint32Profile
#print axioms elevenZeroEndpoint32Irreducible
#print axioms elevenZeroEndpoint32Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
