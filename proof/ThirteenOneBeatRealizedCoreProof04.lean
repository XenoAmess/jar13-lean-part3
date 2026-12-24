module

public import ThirteenOneBeatRouteSupport

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.Realized

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Q32

def rows : Rows := [6136, 8128, 8184, 6016, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4032, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q32

namespace Q33

def rows : Rows := [6136, 8128, 8184, 6080, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4032, 4088, 4032, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q33

namespace Q34

def rows : Rows := [6136, 8136, 8176, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4040, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q34

namespace Q35

def rows : Rows := [6136, 8136, 8176, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4040, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q35

namespace Q36

def rows : Rows := [6136, 8136, 8176, 6016, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4040, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q36

namespace Q37

def rows : Rows := [6136, 8160, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4064, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q37

namespace Q38

def rows : Rows := [6136, 8160, 8184, 6016, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4064, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q38

namespace Q39

def rows : Rows := [6136, 8160, 8184, 6080, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4064, 4088, 4032, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q39

end ThirteenNoBeatLayout.OneBeatCore.Realized
