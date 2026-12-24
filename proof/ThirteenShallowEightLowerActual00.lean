module

public import ThirteenShallowEightLowerCore00
public import ThirteenShallowEightLowerCore01
public import ThirteenShallowEightLowerCore07
public import ThirteenShallowEightLowerCore09
public import ThirteenShallowEightLowerCore15

@[expose] public section

namespace ThirteenShallowEightLowerTargets.LowerPositives

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q000

def route : Fin 13 → List (Fin 13) := ![[], [2], [], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [20, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1008, 4093]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 6, 504, 2046]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
def source2Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 504, 1022]
theorem source2Order : StrictOrder 11 source2Rows := orderCheck_sound (by decide +kernel)
abbrev source3Order := LowerCores.Q061.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q061.profile
  have level2 := WeakTwoTenDepthDrop.addBeatProfile source2Order source3Order 9
    (by decide +kernel) (by decide +kernel) reached
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 9
    (by decide +kernel) (by decide +kernel) level2
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q030.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q030.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q000

namespace Q001

def route : Fin 13 → List (Fin 13) := ![[], [2], [], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [36, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 992, 4093]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 14, 496, 2046]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
def source2Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 496, 1022]
theorem source2Order : StrictOrder 11 source2Rows := orderCheck_sound (by decide +kernel)
abbrev source3Order := LowerCores.Q061.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q061.profile
  have level2 := WeakTwoTenDepthDrop.addBeatProfile source2Order source3Order 9
    (by decide +kernel) (by decide +kernel) reached
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 9
    (by decide +kernel) (by decide +kernel) level2
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q000.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q000.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q001

namespace Q002

def route : Fin 13 → List (Fin 13) := ![[], [2], [], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [516, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 500, 4093]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 6, 250, 2046]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
def source2Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 250, 1022]
theorem source2Order : StrictOrder 11 source2Rows := orderCheck_sound (by decide +kernel)
abbrev source3Order := LowerCores.Q061.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q061.profile
  have level2 := WeakTwoTenDepthDrop.addBeatProfile source2Order source3Order 9
    (by decide +kernel) (by decide +kernel) reached
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 9
    (by decide +kernel) (by decide +kernel) level2
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q038.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q038.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q002

namespace Q003

def route : Fin 13 → List (Fin 13) := ![[], [2], [], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [516, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 484, 4093]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 14, 242, 2046]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
def source2Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 242, 1022]
theorem source2Order : StrictOrder 11 source2Rows := orderCheck_sound (by decide +kernel)
abbrev source3Order := LowerCores.Q061.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q061.profile
  have level2 := WeakTwoTenDepthDrop.addBeatProfile source2Order source3Order 9
    (by decide +kernel) (by decide +kernel) reached
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 9
    (by decide +kernel) (by decide +kernel) level2
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q004.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q004.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q003

end ThirteenShallowEightLowerTargets.LowerPositives
