module

public import ThirteenShallowEightLowerCore06
public import ThirteenShallowEightLowerCore15

@[expose] public section

namespace ThirteenShallowEightLowerTargets.LowerPositives

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q044

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 1584, 24, 0, 0, 0, 0, 0, 0, 0, 0, 488, 4090]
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

abbrev target0Order := LowerCores.Q024.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q024.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q044

namespace Q045

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 1592, 24, 0, 0, 0, 0, 0, 0, 0, 0, 480, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 12, 0, 0, 0, 0, 0, 0, 0, 0, 240, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q062.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q062.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q025.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q025.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q045

namespace Q046

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 1592, 56, 0, 0, 0, 0, 0, 0, 0, 0, 456, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 28, 0, 0, 0, 0, 0, 0, 0, 0, 228, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q063.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q063.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q026.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q026.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q046

namespace Q047

def route : Fin 13 → List (Fin 13) := ![[3], [], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [2040, 1600, 56, 0, 0, 0, 0, 0, 0, 0, 0, 504, 4090]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
def source1Rows : Rows := [1020, 28, 0, 0, 0, 0, 0, 0, 0, 0, 252, 2044]
theorem source1Order : StrictOrder 12 source1Rows := orderCheck_sound (by decide +kernel)
abbrev source2Order := LowerCores.Q063.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q063.profile
  have level1 := WeakTwoTenDepthDrop.addBeatProfile source1Order source2Order 10
    (by decide +kernel) (by decide +kernel) reached
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 1
    (by decide +kernel) (by decide +kernel) level1
  exact level0

abbrev target0Order := LowerCores.Q060.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q060.profile
  exact reached

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 6 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q047

end ThirteenShallowEightLowerTargets.LowerPositives
