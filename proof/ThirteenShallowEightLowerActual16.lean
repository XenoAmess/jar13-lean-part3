module

public import ThirteenShallowEightLowerCore09
public import ThirteenShallowEightLowerCore18
public import ThirteenShallowEightLowerCore19

@[expose] public section

namespace ThirteenShallowEightLowerTargets.LowerPositives

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Q064

def route : Fin 13 → List (Fin 13) := ![[], [3], [4], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [1008, 3976, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
abbrev source1Order := LowerCores.Q072.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q072.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) reached
  exact level0

def target0Rows : Rows := [1008, 3976, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0]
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

end Q064

namespace Q065

def route : Fin 13 → List (Fin 13) := ![[], [6], [3], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [1008, 4032, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
abbrev source1Order := LowerCores.Q074.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q074.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) reached
  exact level0

def target0Rows : Rows := [1008, 4032, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0]
theorem target0Order : StrictOrder 12 target0Rows := orderCheck_sound (by decide +kernel)
abbrev target1Order := LowerCores.Q037.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q037.profile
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

end Q065

namespace Q066

def route : Fin 13 → List (Fin 13) := ![[], [3], [4], [], [], [], [], [], [], [], [], [], []]
def source0Rows : Rows := [1008, 4040, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
theorem source0Order : StrictOrder 13 source0Rows := orderCheck_sound (by decide +kernel)
abbrev source1Order := LowerCores.Q078.coreOrder
theorem sourceProfile : OrderCategoryDepthAt (CategoryOrder source0Order) 2 2 8 1 := by
  have reached := LowerCores.Q078.profile
  have level0 := WeakTwoTenDepthDrop.addBeatProfile source0Order source1Order 0
    (by decide +kernel) (by decide +kernel) reached
  exact level0

def target0Rows : Rows := [1008, 4040, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0]
theorem target0Order : StrictOrder 12 target0Rows := orderCheck_sound (by decide +kernel)
abbrev target1Order := LowerCores.Q037.coreOrder
theorem targetProfile : OrderCategoryDepthAt (CategoryOrder target0Order) 2 2 6 1 := by
  have reached := LowerCores.Q037.profile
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

end Q066

end ThirteenShallowEightLowerTargets.LowerPositives
