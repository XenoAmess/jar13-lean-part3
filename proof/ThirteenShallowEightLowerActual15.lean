module

public import ThirteenShallowEightLowerCore08
public import ThirteenShallowEightLowerCore09
public import ThirteenShallowEightLowerCore16
public import ThirteenShallowEightLowerCore17

@[expose] public section

namespace ThirteenShallowEightLowerTargets.LowerPositives

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q060

def route : Fin 13 → List (Fin 13) := ![[], [9], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [1008, 3584, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
abbrev source1Order := LowerCores.Q065.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q065.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) reached
  exact level0

def target0Rows : Rows := [1008, 3584, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0]
theorem target0Order : StrictOrder 12 target0Rows := orderCheck_sound (by decide +kernel)
abbrev target1Order := LowerCores.Q034.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q034.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile target0Order target1Order 3
    (by decide +kernel) (by decide +kernel) reached
  exact level0

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q060

namespace Q061

def route : Fin 13 → List (Fin 13) := ![[], [8], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [1008, 3840, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
abbrev source1Order := LowerCores.Q066.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q066.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) reached
  exact level0

def target0Rows : Rows := [1008, 3840, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0]
theorem target0Order : StrictOrder 12 target0Rows := orderCheck_sound (by decide +kernel)
abbrev target1Order := LowerCores.Q035.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q035.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile target0Order target1Order 3
    (by decide +kernel) (by decide +kernel) reached
  exact level0

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q061

namespace Q062

def route : Fin 13 → List (Fin 13) := ![[], [3], [4], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [1008, 3848, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
abbrev source1Order := LowerCores.Q068.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q068.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) reached
  exact level0

def target0Rows : Rows := [1008, 3848, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0]
theorem target0Order : StrictOrder 12 target0Rows := orderCheck_sound (by decide +kernel)
abbrev target1Order := LowerCores.Q035.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q035.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile target0Order target1Order 3
    (by decide +kernel) (by decide +kernel) reached
  exact level0

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q062

namespace Q063

def route : Fin 13 → List (Fin 13) := ![[], [7], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [1008, 3968, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
abbrev source1Order := LowerCores.Q069.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q069.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) reached
  exact level0

def target0Rows : Rows := [1008, 3968, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0]
theorem target0Order : StrictOrder 12 target0Rows := orderCheck_sound (by decide +kernel)
abbrev target1Order := LowerCores.Q036.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q036.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile target0Order target1Order 3
    (by decide +kernel) (by decide +kernel) reached
  exact level0

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q063

end ThirteenShallowEightLowerTargets.LowerPositives
