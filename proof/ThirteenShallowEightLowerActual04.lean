module

public import ThirteenShallowEightLowerCore02
public import ThirteenShallowEightLowerCore11
public import ThirteenShallowEightLowerCore15
public import ThirteenShallowEightLowerCore16

@[expose] public section

namespace ThirteenShallowEightLowerTargets.LowerPositives

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q016

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 104, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1944, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 972, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q064.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q064.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q046.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q046.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q016

namespace Q017

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 112, 56, 0, 0, 0, 0, 0, 0, 0, 0, 1992, 4090]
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

abbrev target0Order := LowerCores.Q047.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q047.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q017

namespace Q018

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 120, 56, 0, 0, 0, 0, 0, 0, 0, 0, 1984, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 28, 0, 0, 0, 0, 0, 0, 0, 0, 992, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q063.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q063.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q010.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q010.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q018

namespace Q019

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 120, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1928, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 964, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q064.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q064.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q011.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q011.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q019

end ThirteenShallowEightLowerTargets.LowerPositives
