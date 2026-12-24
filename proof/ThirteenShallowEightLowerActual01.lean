module

public import ThirteenShallowEightLowerCore01
public import ThirteenShallowEightLowerCore09
public import ThirteenShallowEightLowerCore10
public import ThirteenShallowEightLowerCore15

@[expose] public section

namespace ThirteenShallowEightLowerTargets.LowerPositives

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q004

def route : Fin 13 → List (Fin 13) := ![[], [2], [], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [520, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 484, 4093]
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

abbrev target0Order := LowerCores.Q005.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q005.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q004

namespace Q005

def route : Fin 13 → List (Fin 13) := ![[], [2], [], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [528, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 500, 4093]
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

abbrev target0Order := LowerCores.Q039.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q039.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q005

namespace Q006

def route : Fin 13 → List (Fin 13) := ![[], [2], [], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [544, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 484, 4093]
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

abbrev target0Order := LowerCores.Q006.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q006.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q006

namespace Q007

def route : Fin 13 → List (Fin 13) := ![[], [2], [], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [1792, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1276, 4093]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 0, 638, 2046]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
def source2Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 126, 1022]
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

abbrev target0Order := LowerCores.Q040.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q040.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q007

end ThirteenShallowEightLowerTargets.LowerPositives
