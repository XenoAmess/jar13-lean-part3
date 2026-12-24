module

public import ThirteenOneBeatRouteSupport

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore.Realized

open FiniteTopology Topology

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Q24

def rows : Rows := [6136, 8064, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3968, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q24

namespace Q25

def rows : Rows := [6136, 8064, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3968, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q25

namespace Q26

def rows : Rows := [6136, 8064, 8184, 6016, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3968, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q26

namespace Q27

def rows : Rows := [6136, 8072, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3976, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q27

namespace Q28

def rows : Rows := [6136, 8072, 8176, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3976, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q28

namespace Q29

def rows : Rows := [6136, 8072, 8176, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 3976, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q29

namespace Q30

def rows : Rows := [6136, 8128, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4032, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q30

namespace Q31

def rows : Rows := [6136, 8128, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0]
def core := (show Rows from [4088, 4032, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0])
theorem order : StrictOrder 12 core := orderCheck_sound (by decide +kernel)
theorem has_core (ord : StrictOrder 13 rows) :
    ∃ t : CategoryOrder ord, (UpBeat t ∨ DownBeat t) ∧ NoBeat {z // z ≠ t} :=
  has_oneBeat_core_of_certificate ord order 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms has_core

end Q31

end ThirteenNoBeatLayout.OneBeatCore.Realized
