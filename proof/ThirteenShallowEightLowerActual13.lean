module

public import ThirteenShallowEightLowerCore00
public import ThirteenShallowEightLowerCore08
public import ThirteenShallowEightLowerCore16
public import ThirteenShallowEightLowerCore17
public import ThirteenShallowEightLowerCore19
public import ThirteenShallowEightLowerCore20

@[expose] public section

namespace ThirteenShallowEightLowerTargets.LowerPositives

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q052

def route : Fin 13 → List (Fin 13) := ![[], [7], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [240, 3968, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
abbrev source1Order := LowerCores.Q071.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q071.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) reached
  exact level0

def target0Rows : Rows := [240, 3968, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0]
theorem target0Order : StrictOrder 12 target0Rows := orderCheck_sound (by decide +kernel)
abbrev target1Order := LowerCores.Q001.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q001.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile target0Order target1Order 3
    (by decide +kernel) (by decide +kernel) reached
  exact level0

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q052

namespace Q053

def route : Fin 13 → List (Fin 13) := ![[], [6], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [240, 4032, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
abbrev source1Order := LowerCores.Q076.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q076.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) reached
  exact level0

def target0Rows : Rows := [240, 4032, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0]
theorem target0Order : StrictOrder 12 target0Rows := orderCheck_sound (by decide +kernel)
abbrev target1Order := LowerCores.Q032.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q032.profile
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

end Q053

namespace Q054

def route : Fin 13 → List (Fin 13) := ![[], [3], [4], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [240, 4040, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
abbrev source1Order := LowerCores.Q080.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q080.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) reached
  exact level0

def target0Rows : Rows := [240, 4040, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 0]
theorem target0Order : StrictOrder 12 target0Rows := orderCheck_sound (by decide +kernel)
abbrev target1Order := LowerCores.Q032.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q032.profile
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

end Q054

namespace Q055

def route : Fin 13 → List (Fin 13) := ![[], [8], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [496, 3840, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
abbrev source1Order := LowerCores.Q067.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q067.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) reached
  exact level0

def target0Rows : Rows := [496, 3840, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0]
theorem target0Order : StrictOrder 12 target0Rows := orderCheck_sound (by decide +kernel)
abbrev target1Order := LowerCores.Q002.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 5 1 := by
  have reached := LowerCores.Q002.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile target0Order target1Order 3
    (by decide +kernel) (by decide +kernel) reached
  exact level0

theorem actual_profile : MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows source0Order 12) 8 1 5 1 :=
  profile_of_rows source0Order target0Order (by decide +kernel) (by decide +kernel) route
    (by decide +kernel) (by decide +kernel) sourceProfile targetProfile
theorem marked_irreducible : NoSameColorBeat
    (fun x : CategoryOrder source0Order => x = (show CategoryOrder source0Order from (12 : Fin 13))) :=
  ThirteenShallowEightSeven.noSameColorBeat_of_row_check source0Order (by decide +kernel)

#print axioms actual_profile
#print axioms marked_irreducible

end Q055

end ThirteenShallowEightLowerTargets.LowerPositives
