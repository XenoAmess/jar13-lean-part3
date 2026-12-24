module

public import ThirteenBeatChainCertificates

@[expose] public section

namespace ThirteenTenCore.Realized

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace Q00

def row0 : Rows := [1028, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2040, 4093]
def row1 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1020, 2046]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 508, 1022]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)
def row3 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 510]
theorem ord3 : StrictOrder 10 row3 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 3 (CategoryOrder ord) := by
  have h3 : BeatChainToNoBeat 0 (CategoryOrder ord3) := noBeat_of_checked_core ord3 (by decide +kernel)
  have h2 : BeatChainToNoBeat 1 (CategoryOrder ord2) := append_beat_chain_certificate ord2 ord3 9 (by decide +kernel) (by decide +kernel) h3
  have h1 : BeatChainToNoBeat 2 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 9 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q00

namespace Q01

def row0 : Rows := [1052, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 2028, 4093]
def row1 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 6, 1014, 2046]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 502, 1022]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)
def row3 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 510]
theorem ord3 : StrictOrder 10 row3 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 3 (CategoryOrder ord) := by
  have h3 : BeatChainToNoBeat 0 (CategoryOrder ord3) := noBeat_of_checked_core ord3 (by decide +kernel)
  have h2 : BeatChainToNoBeat 1 (CategoryOrder ord2) := append_beat_chain_certificate ord2 ord3 9 (by decide +kernel) (by decide +kernel) h3
  have h1 : BeatChainToNoBeat 2 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 9 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q01

namespace Q02

def row0 : Rows := [1084, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 2012, 4093]
def row1 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 14, 1006, 2046]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 494, 1022]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)
def row3 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 510]
theorem ord3 : StrictOrder 10 row3 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 3 (CategoryOrder ord) := by
  have h3 : BeatChainToNoBeat 0 (CategoryOrder ord3) := noBeat_of_checked_core ord3 (by decide +kernel)
  have h2 : BeatChainToNoBeat 1 (CategoryOrder ord2) := append_beat_chain_certificate ord2 ord3 9 (by decide +kernel) (by decide +kernel) h3
  have h1 : BeatChainToNoBeat 2 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 9 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q02

namespace Q03

def row0 : Rows := [1148, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 60, 1980, 4093]
def row1 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 30, 990, 2046]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 478, 1022]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)
def row3 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 510]
theorem ord3 : StrictOrder 10 row3 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 3 (CategoryOrder ord) := by
  have h3 : BeatChainToNoBeat 0 (CategoryOrder ord3) := noBeat_of_checked_core ord3 (by decide +kernel)
  have h2 : BeatChainToNoBeat 1 (CategoryOrder ord2) := append_beat_chain_certificate ord2 ord3 9 (by decide +kernel) (by decide +kernel) h3
  have h1 : BeatChainToNoBeat 2 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 9 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q03

end ThirteenTenCore.Realized
