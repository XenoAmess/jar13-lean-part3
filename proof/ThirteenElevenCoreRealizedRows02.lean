module

public import ThirteenBeatChainCertificates

@[expose] public section

namespace ThirteenElevenCore.Realized

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace Q08

def row0 : Rows := [136, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1912, 4089]
def row1 : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 956, 2044]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 1020]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 2 (CategoryOrder ord) := by
  have h2 : BeatChainToNoBeat 0 (CategoryOrder ord2) := noBeat_of_checked_core ord2 (by decide +kernel)
  have h1 : BeatChainToNoBeat 1 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q08

namespace Q09

def row0 : Rows := [136, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 2032, 4089]
def row1 : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 1016, 2044]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 1020]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 2 (CategoryOrder ord) := by
  have h2 : BeatChainToNoBeat 0 (CategoryOrder ord2) := noBeat_of_checked_core ord2 (by decide +kernel)
  have h1 : BeatChainToNoBeat 1 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q09

namespace Q10

def row0 : Rows := [192, 2040, 56, 0, 0, 0, 0, 0, 0, 0, 0, 1912, 4089]
def row1 : Rows := [1020, 28, 0, 0, 0, 0, 0, 0, 0, 0, 956, 2044]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [1020, 28, 0, 0, 0, 0, 0, 0, 0, 0, 1020]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 2 (CategoryOrder ord) := by
  have h2 : BeatChainToNoBeat 0 (CategoryOrder ord2) := noBeat_of_checked_core ord2 (by decide +kernel)
  have h1 : BeatChainToNoBeat 1 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q10

namespace Q11

def row0 : Rows := [384, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1784, 4089]
def row1 : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 892, 2044]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 1020]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 2 (CategoryOrder ord) := by
  have h2 : BeatChainToNoBeat 0 (CategoryOrder ord2) := noBeat_of_checked_core ord2 (by decide +kernel)
  have h1 : BeatChainToNoBeat 1 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q11

end ThirteenElevenCore.Realized
