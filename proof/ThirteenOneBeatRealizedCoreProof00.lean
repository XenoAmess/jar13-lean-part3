module

public import ThirteenOneBeatRouteSupport

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.Realized

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Q00

def rows : Rows := [48, 4064, 4088, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [2032, 2044, 2032, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q00

namespace Q01

def rows : Rows := [112, 4064, 4088, 4032, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [2032, 2044, 2016, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q01

namespace Q02

def rows : Rows := [112, 4072, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [2036, 2040, 2016, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q02

namespace Q03

def rows : Rows := [240, 4064, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [2032, 2044, 1984, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q03

namespace Q04

def rows : Rows := [240, 4072, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [2036, 2040, 1984, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q04

namespace Q05

def rows : Rows := [496, 4064, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [2032, 2044, 1920, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q05

namespace Q06

def rows : Rows := [496, 4072, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [2036, 2040, 1920, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q06

namespace Q07

def rows : Rows := [2032, 3072, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089]
def core := (show Rows from [1536, 2044, 1536, 0, 0, 0, 0, 0, 0, 0, 0, 2044])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q07

end ThirteenNoBeatLayout.OneBeatCore.Realized
