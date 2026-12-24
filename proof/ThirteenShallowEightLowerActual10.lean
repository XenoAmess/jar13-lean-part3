module

public import ThirteenShallowEightLowerCore05
public import ThirteenShallowEightLowerCore14
public import ThirteenShallowEightLowerCore15
public import ThirteenShallowEightLowerCore16

@[expose] public section

namespace ThirteenShallowEightLowerTargets.LowerPositives

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q040

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 1544, 120, 0, 0, 0, 0, 0, 0, 0, 0, 504, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 252, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q064.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q064.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q058.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q058.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q040

namespace Q041

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 1560, 24, 0, 0, 0, 0, 0, 0, 0, 0, 488, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 12, 0, 0, 0, 0, 0, 0, 0, 0, 244, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q062.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q062.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q022.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q022.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q041

namespace Q042

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 1568, 24, 0, 0, 0, 0, 0, 0, 0, 0, 504, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 12, 0, 0, 0, 0, 0, 0, 0, 0, 252, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q062.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q062.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q059.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q059.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q042

namespace Q043

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 1576, 56, 0, 0, 0, 0, 0, 0, 0, 0, 472, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 28, 0, 0, 0, 0, 0, 0, 0, 0, 236, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q063.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q063.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q023.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q023.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q043

end ThirteenShallowEightLowerTargets.LowerPositives
