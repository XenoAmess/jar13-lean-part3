module

public import ThirteenOneBeatRouteSupport

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.Realized

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Q40

def rows : Rows := [6136, 8160, 8184, 6112, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4064, 4088, 4064, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q40

namespace Q41

def rows : Rows := [6136, 8168, 8176, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4072, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q41

namespace Q42

def rows : Rows := [6136, 8168, 8176, 6016, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4072, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q42

namespace Q43

def rows : Rows := [6136, 8168, 8176, 6080, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4072, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q43

end ThirteenNoBeatLayout.OneBeatCore.Realized
