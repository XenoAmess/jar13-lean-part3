module

public import ThirteenShallowEightLowerCore04
public import ThirteenShallowEightLowerCore05
public import ThirteenShallowEightLowerCore13
public import ThirteenShallowEightLowerCore15
public import ThirteenShallowEightLowerCore16

@[expose] public section

namespace ThirteenShallowEightLowerTargets.LowerPositives

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q032

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 1144, 56, 0, 0, 0, 0, 0, 0, 0, 0, 960, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 28, 0, 0, 0, 0, 0, 0, 0, 0, 480, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q063.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q063.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q018.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q018.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q032

namespace Q033

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 1144, 120, 0, 0, 0, 0, 0, 0, 0, 0, 904, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 452, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q064.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q064.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q019.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q019.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q033

namespace Q034

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 1216, 120, 0, 0, 0, 0, 0, 0, 0, 0, 952, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 476, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q064.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q064.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q054.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q054.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q034

namespace Q035

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 1248, 120, 0, 0, 0, 0, 0, 0, 0, 0, 920, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 460, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q064.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q064.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q020.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q020.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q035

end ThirteenShallowEightLowerTargets.LowerPositives
