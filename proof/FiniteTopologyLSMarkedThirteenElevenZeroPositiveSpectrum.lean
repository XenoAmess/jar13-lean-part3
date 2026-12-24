module

public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint2To3
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint3To2
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint3To4
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint4To2
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint4To3
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint4To5
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint5To2
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint5To3
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint5To4
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint6To2
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint6To3
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint6To4
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint6To5
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint7To3
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint7To4
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint7To5
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint7To6
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint8To4
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint8To5
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint8To6
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint8To7
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint9To5
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint9To6
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint9To7
public import FiniteTopologyLSMarkedThirteenElevenZeroEndpoint9To8

import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def elevenUpperKnownOrdinaryPairs : Fin 25 → Nat × Nat :=
  ![(2,3), (3,2), (3,4), (4,2), (4,3), (4,5), (5,2), (5,3), (5,4), (6,2), (6,3), (6,4), (6,5), (7,3), (7,4), (7,5), (7,6), (8,4), (8,5), (8,6), (8,7), (9,5), (9,6), (9,7), (9,8)]

private theorem packElevenUpperEndpoint {row : Rows} (order : StrictOrder 13 row)
    {a i b j : Nat} (actual : HasAtlasProfile (ofRows order (0 : Fin 13)) a i b j)
    (geometry : UpperLinkGeometry (ofRows order (0 : Fin 13)) 0 11 1) :
    ∃ M : MarkedOrder.{0}, Finite M.Point ∧ Nat.card M.Point = 13 ∧
      HasAtlasProfile M a i b j ∧ UpperLinkGeometry M 0 11 1 := by
  refine ⟨ofRows order (0 : Fin 13),?_,?_,actual,geometry⟩
  · change Finite (Fin 13)
    infer_instance
  · exact Nat.card_fin 13

/-- Every indexed endpoint has an actual irreducible thirteen-point witness
with exactly one incomparable point and an eleven-point strict upper link. -/
theorem actual_eleven_upper_known_endpoints (x : Fin 25) :
    let endpoint := elevenUpperKnownOrdinaryPairs x
    ∃ M : MarkedOrder.{0}, Finite M.Point ∧ Nat.card M.Point = 13 ∧
      HasAtlasProfile M endpoint.1 (if endpoint.1 = 2 then 0 else 1)
        endpoint.2 (if endpoint.2 = 2 then 0 else 1) ∧
      UpperLinkGeometry M 0 11 1 := by
  fin_cases x
  · exact packElevenUpperEndpoint elevenZeroEndpoint23Order elevenZeroEndpoint23Profile elevenZeroEndpoint23Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint32Order elevenZeroEndpoint32Profile elevenZeroEndpoint32Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint34Order elevenZeroEndpoint34Profile elevenZeroEndpoint34Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint42Order elevenZeroEndpoint42Profile elevenZeroEndpoint42Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint43Order elevenZeroEndpoint43Profile elevenZeroEndpoint43Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint45Order elevenZeroEndpoint45Profile elevenZeroEndpoint45Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint52Order elevenZeroEndpoint52Profile elevenZeroEndpoint52Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint53Order elevenZeroEndpoint53Profile elevenZeroEndpoint53Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint54Order elevenZeroEndpoint54Profile elevenZeroEndpoint54Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint62Order elevenZeroEndpoint62Profile elevenZeroEndpoint62Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint63Order elevenZeroEndpoint63Profile elevenZeroEndpoint63Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint64Order elevenZeroEndpoint64Profile elevenZeroEndpoint64Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint65Order elevenZeroEndpoint65Profile elevenZeroEndpoint65Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint73Order elevenZeroEndpoint73Profile elevenZeroEndpoint73Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint74Order elevenZeroEndpoint74Profile elevenZeroEndpoint74Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint75Order elevenZeroEndpoint75Profile elevenZeroEndpoint75Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint76Order elevenZeroEndpoint76Profile elevenZeroEndpoint76Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint84Order elevenZeroEndpoint84Profile elevenZeroEndpoint84Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint85Order elevenZeroEndpoint85Profile elevenZeroEndpoint85Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint86Order elevenZeroEndpoint86Profile elevenZeroEndpoint86Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint87Order elevenZeroEndpoint87Profile elevenZeroEndpoint87Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint95Order elevenZeroEndpoint95Profile elevenZeroEndpoint95Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint96Order elevenZeroEndpoint96Profile elevenZeroEndpoint96Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint97Order elevenZeroEndpoint97Profile elevenZeroEndpoint97Geometry
  · exact packElevenUpperEndpoint elevenZeroEndpoint98Order elevenZeroEndpoint98Profile elevenZeroEndpoint98Geometry

#print axioms actual_eleven_upper_known_endpoints

end FiniteTopology.MarkedOrder.ThirteenOneSide
