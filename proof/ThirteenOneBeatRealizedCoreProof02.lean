module

public import ThirteenOneBeatRouteSupport

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.Realized

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Q16

def rows : Rows := [6136, 7680, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3584, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q16

namespace Q17

def rows : Rows := [6136, 7688, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3592, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q17

namespace Q18

def rows : Rows := [6136, 7936, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3840, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q18

namespace Q19

def rows : Rows := [6136, 7936, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3840, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q19

namespace Q20

def rows : Rows := [6136, 7936, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3840, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q20

namespace Q21

def rows : Rows := [6136, 7944, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3848, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q21

namespace Q22

def rows : Rows := [6136, 7944, 8176, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3848, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q22

namespace Q23

def rows : Rows := [6136, 8064, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3968, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q23

end ThirteenNoBeatLayout.OneBeatCore.Realized
