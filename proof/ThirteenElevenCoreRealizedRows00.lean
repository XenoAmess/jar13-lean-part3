module

public import ThirteenBeatChainCertificates

@[expose] public section

namespace ThirteenElevenCore.Realized

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace Q00

def row0 : Rows := [24, 2040, 24, 0, 0, 0, 0, 0, 0, 0, 0, 2024, 4089]
def row1 : Rows := [1020, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1012, 2044]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [1020, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1020]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 2 (CategoryOrder ord) := by
  have h2 : BeatChainToNoBeat 0 (CategoryOrder ord2) := noBeat_of_checked_core ord2 (by decide +kernel)
  have h1 : BeatChainToNoBeat 1 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q00

namespace Q01

def row0 : Rows := [24, 2040, 56, 0, 0, 0, 0, 0, 0, 0, 0, 2024, 4089]
def row1 : Rows := [1020, 28, 0, 0, 0, 0, 0, 0, 0, 0, 1012, 2044]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [1020, 28, 0, 0, 0, 0, 0, 0, 0, 0, 1020]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 2 (CategoryOrder ord) := by
  have h2 : BeatChainToNoBeat 0 (CategoryOrder ord2) := noBeat_of_checked_core ord2 (by decide +kernel)
  have h1 : BeatChainToNoBeat 1 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q01

namespace Q02

def row0 : Rows := [24, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 2024, 4089]
def row1 : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 1012, 2044]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [1020, 60, 0, 0, 0, 0, 0, 0, 0, 0, 1020]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 2 (CategoryOrder ord) := by
  have h2 : BeatChainToNoBeat 0 (CategoryOrder ord2) := noBeat_of_checked_core ord2 (by decide +kernel)
  have h1 : BeatChainToNoBeat 1 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q02

namespace Q03

def row0 : Rows := [40, 2040, 24, 0, 0, 0, 0, 0, 0, 0, 0, 2008, 4089]
def row1 : Rows := [1020, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1004, 2044]
theorem ord1 : StrictOrder 12 row1 := orderCheck_sound (by decide +kernel)
def row2 : Rows := [1020, 12, 0, 0, 0, 0, 0, 0, 0, 0, 1020]
theorem ord2 : StrictOrder 11 row2 := orderCheck_sound (by decide +kernel)

theorem check (ord : StrictOrder 13 row0) : BeatChainToNoBeat 2 (CategoryOrder ord) := by
  have h2 : BeatChainToNoBeat 0 (CategoryOrder ord2) := noBeat_of_checked_core ord2 (by decide +kernel)
  have h1 : BeatChainToNoBeat 1 (CategoryOrder ord1) := append_beat_chain_certificate ord1 ord2 10 (by decide +kernel) (by decide +kernel) h2
  exact append_beat_chain_certificate ord ord1 0 (by decide +kernel) (by decide +kernel) h1

#print axioms check

end Q03

end ThirteenElevenCore.Realized
