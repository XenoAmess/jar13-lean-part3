module

public import FiniteTopologyModernSevenR6Sources
import all FiniteTopologyModernSevenR6Sources
import all FiniteTopologyModernTwelveSevenDeepRows
public import FiniteTopologyModernSevenHeightOneTarget07
import all FiniteTopologyModernSevenHeightOneTarget07
public import FiniteTopologyModernSevenHeightOneTarget14
import all FiniteTopologyModernSevenHeightOneTarget14
public import FiniteTopologyModernSevenHeightOneTarget17
import all FiniteTopologyModernSevenHeightOneTarget17
public import FiniteTopologyModernSevenHeightOneTarget20
import all FiniteTopologyModernSevenHeightOneTarget20
public import FiniteTopologyModernSevenHeightOneTarget21
import all FiniteTopologyModernSevenHeightOneTarget21

@[expose] public section

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints

open Topology

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

namespace Target07

theorem actual : HasAtlasProfile (ofRows (TwelveDeepSevenRows.order 7) (Fin.last 11))
    7 2 6 2 := by
  let source := TwelveDeepSevenRows.order 7
  let target := orderCheck_sound (show orderCheck 11 targetRows = true by decide +kernel)
  have agrees : ∀ i j : Fin 11, strict targetRows i j =
      strict (TwelveDeepSevenRows.row 7) i.castSucc j.castSucc := by decide +kernel
  let survivorIso := TwelveDeepSevenSame.finalLabelDeleteIso source target agrees
  have initial : OrderCategoryDepthAt (CategoryOrder source) 2 2 7 2 :=
    TwelveDeepSevenRows.source_profile_of_r6_representative 0
  have connectedAndWeak := TwelveDeepSevenRows.connected_weak 7
  exact @TwelveDeepSevenSame.actual_of_ordered_endpoints (CategoryOrder source) (CategoryOrder target)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (Fin.last 11) 7 2 6 2 (by decide) connectedAndWeak.1 connectedAndWeak.2 initial
    (profile target) survivorIso

#print axioms actual

end Target07

namespace Target14

theorem actual : HasAtlasProfile (ofRows (TwelveDeepSevenRows.order 14) (Fin.last 11))
    7 2 6 2 := by
  let source := TwelveDeepSevenRows.order 14
  let target := orderCheck_sound (show orderCheck 11 targetRows = true by decide +kernel)
  have agrees : ∀ i j : Fin 11, strict targetRows i j =
      strict (TwelveDeepSevenRows.row 14) i.castSucc j.castSucc := by decide +kernel
  let survivorIso := TwelveDeepSevenSame.finalLabelDeleteIso source target agrees
  have initial : OrderCategoryDepthAt (CategoryOrder source) 2 2 7 2 :=
    TwelveDeepSevenRows.source_profile_of_r6_representative 1
  have connectedAndWeak := TwelveDeepSevenRows.connected_weak 14
  exact @TwelveDeepSevenSame.actual_of_ordered_endpoints (CategoryOrder source) (CategoryOrder target)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (Fin.last 11) 7 2 6 2 (by decide) connectedAndWeak.1 connectedAndWeak.2 initial
    (profile target) survivorIso

#print axioms actual

end Target14

namespace Target17

theorem actual : HasAtlasProfile (ofRows (TwelveDeepSevenRows.order 17) (Fin.last 11))
    7 2 6 2 := by
  let source := TwelveDeepSevenRows.order 17
  let target := orderCheck_sound (show orderCheck 11 targetRows = true by decide +kernel)
  have agrees : ∀ i j : Fin 11, strict targetRows i j =
      strict (TwelveDeepSevenRows.row 17) i.castSucc j.castSucc := by decide +kernel
  let survivorIso := TwelveDeepSevenSame.finalLabelDeleteIso source target agrees
  have initial : OrderCategoryDepthAt (CategoryOrder source) 2 2 7 2 :=
    TwelveDeepSevenRows.source_profile_of_r6_representative 2
  have connectedAndWeak := TwelveDeepSevenRows.connected_weak 17
  exact @TwelveDeepSevenSame.actual_of_ordered_endpoints (CategoryOrder source) (CategoryOrder target)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (Fin.last 11) 7 2 6 2 (by decide) connectedAndWeak.1 connectedAndWeak.2 initial
    (profile target) survivorIso

#print axioms actual

end Target17

namespace Target20

theorem actual : HasAtlasProfile (ofRows (TwelveDeepSevenRows.order 20) (Fin.last 11))
    7 2 6 2 := by
  let source := TwelveDeepSevenRows.order 20
  let target := orderCheck_sound (show orderCheck 11 targetRows = true by decide +kernel)
  have agrees : ∀ i j : Fin 11, strict targetRows i j =
      strict (TwelveDeepSevenRows.row 20) i.castSucc j.castSucc := by decide +kernel
  let survivorIso := TwelveDeepSevenSame.finalLabelDeleteIso source target agrees
  have initial : OrderCategoryDepthAt (CategoryOrder source) 2 2 7 2 :=
    TwelveDeepSevenRows.source_profile_of_r6_representative 3
  have connectedAndWeak := TwelveDeepSevenRows.connected_weak 20
  exact @TwelveDeepSevenSame.actual_of_ordered_endpoints (CategoryOrder source) (CategoryOrder target)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (Fin.last 11) 7 2 6 2 (by decide) connectedAndWeak.1 connectedAndWeak.2 initial
    (profile target) survivorIso

#print axioms actual

end Target20

namespace Target21

theorem actual : HasAtlasProfile (ofRows (TwelveDeepSevenRows.order 21) (Fin.last 11))
    7 2 6 2 := by
  let source := TwelveDeepSevenRows.order 21
  let target := orderCheck_sound (show orderCheck 11 targetRows = true by decide +kernel)
  have agrees : ∀ i j : Fin 11, strict targetRows i j =
      strict (TwelveDeepSevenRows.row 21) i.castSucc j.castSucc := by decide +kernel
  let survivorIso := TwelveDeepSevenSame.finalLabelDeleteIso source target agrees
  have initial : OrderCategoryDepthAt (CategoryOrder source) 2 2 7 2 :=
    TwelveDeepSevenRows.source_profile_of_r6_representative 4
  have connectedAndWeak := TwelveDeepSevenRows.connected_weak 21
  exact @TwelveDeepSevenSame.actual_of_ordered_endpoints (CategoryOrder source) (CategoryOrder target)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (Fin.last 11) 7 2 6 2 (by decide) connectedAndWeak.1 connectedAndWeak.2 initial
    (profile target) survivorIso

#print axioms actual

end Target21

end FiniteTopology.MarkedOrder.TwelveDeepSevenEndpoints
