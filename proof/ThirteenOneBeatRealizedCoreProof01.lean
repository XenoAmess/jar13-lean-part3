module

public import ThirteenOneBeatRouteSupport

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.Realized

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Q08

def rows : Rows := [2032, 3584, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [1792, 2044, 1536, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q08

namespace Q09

def rows : Rows := [2032, 3592, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [1796, 2040, 1536, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q09

namespace Q10

def rows : Rows := [2032, 3840, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [1920, 2044, 1536, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q10

namespace Q11

def rows : Rows := [2032, 3848, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [1924, 2040, 1536, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q11

namespace Q12

def rows : Rows := [2032, 3968, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [1984, 2044, 1536, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q12

namespace Q13

def rows : Rows := [2032, 3976, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [1988, 2040, 1536, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q13

namespace Q14

def rows : Rows := [6136, 7168, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3072, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q14

namespace Q15

def rows : Rows := [6136, 7680, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3584, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q15

end ThirteenNoBeatLayout.OneBeatCore.Realized
