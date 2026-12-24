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

def elevenZeroEndpoint23Rows : Rows := [4094,0,0,0,0,20,20,24,24,408,222,380,958]

theorem elevenZeroEndpoint23Order : StrictOrder 13 elevenZeroEndpoint23Rows := orderCheck_sound (by decide +kernel)

theorem elevenZeroEndpoint23CutOrder : StrictOrder 12 (deletionRows elevenZeroEndpoint23Rows (0 : Fin 13)) :=
  deletionOrder elevenZeroEndpoint23Order 0

def elevenZeroEndpoint23SourceRows : Rows := [6,0,0,6]

theorem elevenZeroEndpoint23SourceCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint23Order)) 2 := by
  have reduced : reduceRows 13 (elevenZeroEndpoint23Rows) [10,6,2,4,4,2,2,3,3] =
      some (4,elevenZeroEndpoint23SourceRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint23Order reduced
  apply (sound 2).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,1,3],[[0,1,2,3],[1,1,2,3],[3,3,2,3]]⟩,⟨[0,2,3],[[0,1,2,3],[2,1,2,3],[3,1,3,3]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[1,2],⟨[0,1,2,3],[[0,1,2,3]]⟩⟩])
  decide +kernel

def elevenZeroEndpoint23TargetRows : Rows := [0,0,0,0,10,10,12,12,111,190,223]

theorem elevenZeroEndpoint23TargetCategory : HasOrdinaryCategory (WithLowerSet (CategoryOrder elevenZeroEndpoint23CutOrder)) 3 := by
  have reduced : reduceRows 12 (deletionRows elevenZeroEndpoint23Rows (0 : Fin 13)) [8] =
      some (11,elevenZeroEndpoint23TargetRows) := by decide +kernel
  obtain ⟨core,sound⟩ := reduceRows_ordinary_sound elevenZeroEndpoint23CutOrder reduced
  apply (sound 3).mpr
  apply ordinary_of_checked_covers core (by decide) (by decide)
    (charts := [⟨[0,8,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,6,7,0,9,10],[10,1,2,3,4,5,6,7,10,9,10]]⟩,⟨[1,3,4,5,6,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,4,5,3,7,8,9,10],[0,1,2,3,4,5,3,3,8,9,10],[0,1,2,3,4,5,3,3,5,9,10],[0,1,2,3,4,9,3,3,9,9,10],[0,4,2,3,4,9,3,3,9,9,10],[0,4,2,4,4,9,4,4,9,9,10],[0,4,2,4,4,4,4,4,4,4,10],[0,10,2,10,10,10,10,10,10,10,10]]⟩,⟨[2,3,4,5,6,7,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,2,3,3,5,6,7,8,9,10],[0,1,2,3,3,3,6,7,8,9,10],[0,1,2,3,3,3,6,7,6,9,10],[0,1,2,3,3,3,10,7,10,9,10],[0,1,7,3,3,3,10,7,10,9,10],[0,1,7,7,7,7,10,7,10,9,10],[0,1,7,7,7,7,10,7,10,7,10],[0,1,10,10,10,10,10,10,10,10,10]]⟩])
    (by decide +kernel) (by decide +kernel) (traps := [⟨[0,1],⟨[0,1,8,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩,⟨[0,2],⟨[0,2,8,10],[[0,1,2,3,4,5,6,7,8,9,10],[0,1,3,3,4,5,6,7,8,9,10],[0,1,6,3,4,5,6,7,8,9,10]]⟩⟩,⟨[1,2],⟨[1,2,8,9,10],[[0,1,2,3,4,5,6,7,8,9,10]]⟩⟩])
  decide +kernel

theorem elevenZeroEndpoint23Profile : HasAtlasProfile (ofRows elevenZeroEndpoint23Order (0 : Fin 13)) 2 0 3 1 :=
  actual_single_outsider_profile_of_ordinary elevenZeroEndpoint23Order 0
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    elevenZeroEndpoint23SourceCategory elevenZeroEndpoint23TargetCategory
    (sourceObstruction := none) (targetObstruction := none)
    (obstructionCheck_none_of_listOrderEuler (by decide +kernel)) (obstructionCheck_none_of_listOrderEuler (by decide +kernel))

theorem elevenZeroEndpoint23Irreducible :
    NoSameColorBeat (fun x : (ofRows elevenZeroEndpoint23Order (0 : Fin 13)).Point => x = (ofRows elevenZeroEndpoint23Order (0 : Fin 13)).mark) :=
  rowMarkedIrreducible_sound elevenZeroEndpoint23Order 0 (by decide +kernel)

theorem elevenZeroEndpoint23Geometry :
    UpperLinkGeometry (ofRows elevenZeroEndpoint23Order (0 : Fin 13))
      0 11 1 :=
  upperLinkGeometryCheck_sound elevenZeroEndpoint23Order (by decide +kernel)

#print axioms elevenZeroEndpoint23Profile
#print axioms elevenZeroEndpoint23Irreducible
#print axioms elevenZeroEndpoint23Geometry

end FiniteTopology.MarkedOrder.ThirteenOneSide
