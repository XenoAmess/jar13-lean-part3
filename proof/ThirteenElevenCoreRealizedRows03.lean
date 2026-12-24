module

public import ThirteenBeatChainCertificates

@[expose] public section

namespace ThirteenElevenCore.Realized

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace Q12

def row0 : Rows := [6136, 8120, 6264, 0, 0, 0, 4096, 0, 0, 0, 0, 4096, 0]
def row1 : Rows := [3064, 4088, 3128, 0, 0, 0, 0, 0, 0, 0, 2048, 0]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [2040, 2040, 1080, 0, 0, 0, 0, 0, 0, 0, 0]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 2 (CategoryOrder ord) := by
  have h2 : BeatChainToNoBeat 0 (CategoryOrder ord2) := noBeat_of_checked_core ord2 (by decide +kernel)
  have h1 : BeatChainToNoBeat 1 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 6 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q12

namespace Q13

def row0 : Rows := [6136, 8152, 6200, 0, 0, 4096, 0, 0, 0, 0, 0, 4096, 0]
def row1 : Rows := [3064, 4088, 3096, 0, 0, 0, 0, 0, 0, 0, 2048, 0]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [2040, 2040, 1048, 0, 0, 0, 0, 0, 0, 0, 0]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 2 (CategoryOrder ord) := by
  have h2 : BeatChainToNoBeat 0 (CategoryOrder ord2) := noBeat_of_checked_core ord2 (by decide +kernel)
  have h1 : BeatChainToNoBeat 1 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 5 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q13

namespace Q14

def row0 : Rows := [6136, 8168, 6168, 0, 4096, 0, 0, 0, 0, 0, 0, 4096, 0]
def row1 : Rows := [3064, 4088, 3080, 0, 0, 0, 0, 0, 0, 0, 2048, 0]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [2040, 2040, 1032, 0, 0, 0, 0, 0, 0, 0, 0]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 2 (CategoryOrder ord) := by
  have h2 : BeatChainToNoBeat 0 (CategoryOrder ord2) := noBeat_of_checked_core ord2 (by decide +kernel)
  have h1 : BeatChainToNoBeat 1 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 4 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q14

end ThirteenElevenCore.Realized
