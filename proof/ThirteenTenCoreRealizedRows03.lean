module

public import ThirteenBeatChainCertificates

@[expose] public section

namespace ThirteenTenCore.Realized

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace Q12

def row0 : Rows := [6132, 5116, 0, 4096, 0, 0, 0, 0, 0, 0, 4100, 5132, 0]
def row1 : Rows := [3068, 2556, 0, 0, 0, 0, 0, 0, 0, 2052, 2564, 0]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [2044, 1532, 0, 0, 0, 0, 0, 0, 0, 1028, 0]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)
def row3 : Rows := [1020, 1020, 0, 0, 0, 0, 0, 0, 0, 0]
theorem ord3 : StrictOrder 10 row3 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 3 (CategoryOrder ord) := by
  have h3 : BeatChainToNoBeat 0 (CategoryOrder ord3) := noBeat_of_checked_core ord3 (by decide +kernel)
  have h2 : BeatChainToNoBeat 1 (CategoryOrder ord2) := append_beat_chain_certificate ord2 ord3 9 (by decide +kernel) (by decide +kernel) h3
  have h1 : BeatChainToNoBeat 2 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 3 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q12

end ThirteenTenCore.Realized
