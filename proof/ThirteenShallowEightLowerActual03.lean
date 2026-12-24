module

public import ThirteenShallowEightLowerCore02
public import ThirteenShallowEightLowerCore11
public import ThirteenShallowEightLowerCore15

@[expose] public section

namespace ThirteenShallowEightLowerTargets.LowerPositives

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q012

def route : Fin 13 → List (Fin 13) := ![[], [2], [], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [1932, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 1148, 4093]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 6, 574, 2046]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
def source2Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 62, 1022]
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

abbrev target0Order := LowerCores.Q008.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q008.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q012

namespace Q013

def route : Fin 13 → List (Fin 13) := ![[], [2], [], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [1984, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1084, 4093]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 0, 542, 2046]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
def source2Rows : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 30, 1022]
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

abbrev target0Order := LowerCores.Q009.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q009.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q013

namespace Q014

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 56, 24, 0, 0, 0, 0, 0, 0, 0, 0, 2016, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1008, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q062.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q062.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q044.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q044.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q014

namespace Q015

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 56, 56, 0, 0, 0, 0, 0, 0, 0, 0, 1992, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 28, 0, 0, 0, 0, 0, 0, 0, 0, 996, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q063.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q063.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q045.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q045.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q015

end ThirteenShallowEightLowerTargets.LowerPositives
