module

public import FiniteTopologyR192Fin34AssembledPart1First608
public import FiniteTopologyR192OriginalFin34Part1Gate9608To9864
public import FiniteTopologyR192OriginalFin34Part1Gate9864To10120
public import FiniteTopologyR192OriginalFin34Part1Gate10120To10248

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

/-- The first 1,248 original rows of the second Fin34 partition. -/
theorem original_checked_part1_prefix_1248 :
    (second.take 1248).all coveredCached = true := by
  have through864 : (second.take 864).all coveredCached = true := by
    simpa only [show (608 + 256 : Nat) = 864 by rfl] using
      all_take_add second coveredCached (first := 608) (width := 256)
        original_checked_part1_prefix_608 original_checked_part1_window_9608_9864
  have through1120 : (second.take 1120).all coveredCached = true := by
    simpa only [show (864 + 256 : Nat) = 1120 by rfl] using
      all_take_add second coveredCached (first := 864) (width := 256)
        through864 original_checked_part1_window_9864_10120
  simpa only [show (1120 + 128 : Nat) = 1248 by rfl] using
    all_take_add second coveredCached (first := 1120) (width := 128)
      through1120 original_checked_part1_window_10120_10248

#print axioms original_checked_part1_prefix_1248

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
