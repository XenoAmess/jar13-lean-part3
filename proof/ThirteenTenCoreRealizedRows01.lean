module

public import ThirteenBeatChainCertificates

@[expose] public section

namespace ThirteenTenCore.Realized

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace Q04

def row0 : Rows := [1276, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 124, 1916, 4093]
def row1 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 62, 958, 2046]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 446, 1022]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)
def row3 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 510]
theorem ord3 : StrictOrder 10 row3 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 3 (CategoryOrder ord) := by
  have h3 : BeatChainToNoBeat 0 (CategoryOrder ord3) := noBeat_of_checked_core ord3 (by decide +kernel)
  have h2 : BeatChainToNoBeat 1 (CategoryOrder ord2) := append_beat_chain_certificate ord2 ord3 9 (by decide +kernel) (by decide +kernel) h3
  have h1 : BeatChainToNoBeat 2 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 9 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q04

namespace Q05

def row0 : Rows := [1532, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 252, 1788, 4093]
def row1 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 126, 894, 2046]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 382, 1022]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)
def row3 : Rows := [510, 0, 0, 0, 0, 0, 0, 0, 0, 510]
theorem ord3 : StrictOrder 10 row3 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 3 (CategoryOrder ord) := by
  have h3 : BeatChainToNoBeat 0 (CategoryOrder ord3) := noBeat_of_checked_core ord3 (by decide +kernel)
  have h2 : BeatChainToNoBeat 1 (CategoryOrder ord2) := append_beat_chain_certificate ord2 ord3 9 (by decide +kernel) (by decide +kernel) h3
  have h1 : BeatChainToNoBeat 2 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 9 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q05

namespace Q06

def row0 : Rows := [5116, 7160, 4096, 0, 0, 0, 0, 0, 0, 0, 6148, 4096, 0]
def row1 : Rows := [2556, 3580, 0, 0, 0, 0, 0, 0, 0, 3072, 2048, 0]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [1532, 2044, 0, 0, 0, 0, 0, 0, 0, 1024, 0]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)
def row3 : Rows := [1020, 1020, 0, 0, 0, 0, 0, 0, 0, 0]
theorem ord3 : StrictOrder 10 row3 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 3 (CategoryOrder ord) := by
  have h3 : BeatChainToNoBeat 0 (CategoryOrder ord3) := noBeat_of_checked_core ord3 (by decide +kernel)
  have h2 : BeatChainToNoBeat 1 (CategoryOrder ord2) := append_beat_chain_certificate ord2 ord3 9 (by decide +kernel) (by decide +kernel) h3
  have h1 : BeatChainToNoBeat 2 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 9 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 2 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q06

namespace Q07

def row0 : Rows := [5884, 5116, 0, 0, 0, 0, 0, 0, 4096, 0, 4348, 5628, 0]
def row1 : Rows := [3068, 2556, 0, 0, 0, 0, 0, 0, 0, 2300, 2812, 0]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [2044, 1532, 0, 0, 0, 0, 0, 0, 0, 1276, 0]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)
def row3 : Rows := [1020, 1020, 0, 0, 0, 0, 0, 0, 0, 0]
theorem ord3 : StrictOrder 10 row3 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 3 (CategoryOrder ord) := by
  have h3 : BeatChainToNoBeat 0 (CategoryOrder ord3) := noBeat_of_checked_core ord3 (by decide +kernel)
  have h2 : BeatChainToNoBeat 1 (CategoryOrder ord2) := append_beat_chain_certificate ord2 ord3 9 (by decide +kernel) (by decide +kernel) h3
  have h1 : BeatChainToNoBeat 2 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 8 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q07

end ThirteenTenCore.Realized
