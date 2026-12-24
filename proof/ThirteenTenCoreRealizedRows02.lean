module

public import ThirteenBeatChainCertificates

@[expose] public section

namespace ThirteenTenCore.Realized

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace Q08

def row0 : Rows := [6012, 5116, 0, 0, 0, 0, 0, 4096, 0, 0, 4220, 5372, 0]
def row1 : Rows := [3068, 2556, 0, 0, 0, 0, 0, 0, 0, 2172, 2684, 0]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [2044, 1532, 0, 0, 0, 0, 0, 0, 0, 1148, 0]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)
def row3 : Rows := [1020, 1020, 0, 0, 0, 0, 0, 0, 0, 0]
theorem ord3 : StrictOrder 10 row3 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 3 (CategoryOrder ord) := by
  have h3 : BeatChainToNoBeat 0 (CategoryOrder ord3) := noBeat_of_checked_core ord3 (by decide +kernel)
  have h2 : BeatChainToNoBeat 1 (CategoryOrder ord2) := append_beat_chain_certificate ord2 ord3 9 (by decide +kernel) (by decide +kernel) h3
  have h1 : BeatChainToNoBeat 2 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 7 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q08

namespace Q09

def row0 : Rows := [6076, 5116, 0, 0, 0, 0, 4096, 0, 0, 0, 4156, 5244, 0]
def row1 : Rows := [3068, 2556, 0, 0, 0, 0, 0, 0, 0, 2108, 2620, 0]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [2044, 1532, 0, 0, 0, 0, 0, 0, 0, 1084, 0]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)
def row3 : Rows := [1020, 1020, 0, 0, 0, 0, 0, 0, 0, 0]
theorem ord3 : StrictOrder 10 row3 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 3 (CategoryOrder ord) := by
  have h3 : BeatChainToNoBeat 0 (CategoryOrder ord3) := noBeat_of_checked_core ord3 (by decide +kernel)
  have h2 : BeatChainToNoBeat 1 (CategoryOrder ord2) := append_beat_chain_certificate ord2 ord3 9 (by decide +kernel) (by decide +kernel) h3
  have h1 : BeatChainToNoBeat 2 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 6 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q09

namespace Q10

def row0 : Rows := [6108, 5116, 0, 0, 0, 4096, 0, 0, 0, 0, 4124, 5180, 0]
def row1 : Rows := [3068, 2556, 0, 0, 0, 0, 0, 0, 0, 2076, 2588, 0]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [2044, 1532, 0, 0, 0, 0, 0, 0, 0, 1052, 0]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)
def row3 : Rows := [1020, 1020, 0, 0, 0, 0, 0, 0, 0, 0]
theorem ord3 : StrictOrder 10 row3 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 3 (CategoryOrder ord) := by
  have h3 : BeatChainToNoBeat 0 (CategoryOrder ord3) := noBeat_of_checked_core ord3 (by decide +kernel)
  have h2 : BeatChainToNoBeat 1 (CategoryOrder ord2) := append_beat_chain_certificate ord2 ord3 9 (by decide +kernel) (by decide +kernel) h3
  have h1 : BeatChainToNoBeat 2 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 5 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q10

namespace Q11

def row0 : Rows := [6124, 5116, 0, 0, 4096, 0, 0, 0, 0, 0, 4108, 5148, 0]
def row1 : Rows := [3068, 2556, 0, 0, 0, 0, 0, 0, 0, 2060, 2572, 0]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [2044, 1532, 0, 0, 0, 0, 0, 0, 0, 1036, 0]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)
def row3 : Rows := [1020, 1020, 0, 0, 0, 0, 0, 0, 0, 0]
theorem ord3 : StrictOrder 10 row3 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 3 (CategoryOrder ord) := by
  have h3 : BeatChainToNoBeat 0 (CategoryOrder ord3) := noBeat_of_checked_core ord3 (by decide +kernel)
  have h2 : BeatChainToNoBeat 1 (CategoryOrder ord2) := append_beat_chain_certificate ord2 ord3 9 (by decide +kernel) (by decide +kernel) h3
  have h1 : BeatChainToNoBeat 2 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 4 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q11

end ThirteenTenCore.Realized
