module

public import ThirteenShallowEightFourCore00
public import ThirteenShallowEightFourCore01

@[expose] public section

namespace ThirteenShallowEightLowerTargets.FourPositives

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q000

def route : Fin 13 → List (Fin 13) := ![[], [2], [], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [68, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 60, 960, 4093]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 30, 480, 2046]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
def source2Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 480, 1022]
theorem source2Order : StrictOrder 11 source2Rows := orderCheck_sound (by decide +kernel)
abbrev source3Order := FourCores.Q006.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := FourCores.Q006.profile
  have level2 := WeakTwoTenDepthDrop.addBeatProfile source2Order source3Order 9
    (by decide +kernel) (by decide +kernel) reached
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 9
    (by decide +kernel) (by decide +kernel) level2
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := FourCores.Q000.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 4 1 := by
  have reached := FourCores.Q000.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 4 1 :=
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
def source0Rows : Rows := [516, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 60, 452, 4093]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 30, 226, 2046]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
def source2Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 226, 1022]
theorem source2Order : StrictOrder 11 source2Rows := orderCheck_sound (by decide +kernel)
abbrev source3Order := FourCores.Q006.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := FourCores.Q006.profile
  have level2 := WeakTwoTenDepthDrop.addBeatProfile source2Order source3Order 9
    (by decide +kernel) (by decide +kernel) reached
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 9
    (by decide +kernel) (by decide +kernel) level2
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := FourCores.Q001.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 4 1 := by
  have reached := FourCores.Q001.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 4 1 :=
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
def source0Rows : Rows := [520, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 60, 452, 4093]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 30, 226, 2046]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
def source2Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 226, 1022]
theorem source2Order : StrictOrder 11 source2Rows := orderCheck_sound (by decide +kernel)
abbrev source3Order := FourCores.Q006.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := FourCores.Q006.profile
  have level2 := WeakTwoTenDepthDrop.addBeatProfile source2Order source3Order 9
    (by decide +kernel) (by decide +kernel) reached
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 9
    (by decide +kernel) (by decide +kernel) level2
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := FourCores.Q002.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 4 1 := by
  have reached := FourCores.Q002.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 4 1 :=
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
def source0Rows : Rows := [548, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 480, 4093]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 14, 240, 2046]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
def source2Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 240, 1022]
theorem source2Order : StrictOrder 11 source2Rows := orderCheck_sound (by decide +kernel)
abbrev source3Order := FourCores.Q006.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := FourCores.Q006.profile
  have level2 := WeakTwoTenDepthDrop.addBeatProfile source2Order source3Order 9
    (by decide +kernel) (by decide +kernel) reached
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 9
    (by decide +kernel) (by decide +kernel) level2
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := FourCores.Q003.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 4 1 := by
  have reached := FourCores.Q003.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 4 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q003

end ThirteenShallowEightLowerTargets.FourPositives
