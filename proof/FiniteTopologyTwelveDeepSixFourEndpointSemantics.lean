module

public import FiniteTopologyTwelveDeepSixFourSemanticsBlock00
public import FiniteTopologyTwelveDeepSixFourSemanticsBlock01
public import FiniteTopologyTwelveDeepSixFourSemanticsBlock02
public import FiniteTopologyTwelveDeepSixFourSemanticsBlock03
public import FiniteTopologyTwelveDeepSixFourSemanticsBlock04
public import FiniteTopologyTwelveDeepSixFourSemanticsBlock05
public import FiniteTopologyTwelveDeepSixFourSemanticsBlock06
public import FiniteTopologyTwelveDeepSixFourSemanticsBlock07
public import FiniteTopologyTwelveDeepSixFourSemanticsBlock08
public import FiniteTopologyTwelveDeepSixFourSemanticsBlock09
public import FiniteTopologyTwelveDeepSixFourSemanticsBlock10
public import FiniteTopologyTwelveDeepSixFourSemanticsBlock11
public import FiniteTopologyTwelveDeepSixFourSemanticsBlock12
public import FiniteTopologyTwelveDeepSixFourSemanticsBlock13

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour

open Topology

open FiniteTopology.TwelveOrdinarySevenBeatfulFirstEndPoints (Endpoint)

theorem exact_ordinary_and_first_six_four {pair : Candidate} (found : pair ∈ selected)
    (source : StrictOrder 12 pair.1.row) (target : StrictOrder 11 pair.2.row) :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder source)) 6 ∧
      HasOrdinaryCategory (WithLowerSet (CategoryOrder target)) 4 ∧
      pair.1.Holds source ∧ pair.2.Holds target := by
  have split : selected = sixFour000Candidates ++ sixFour004Candidates ++ sixFour008Candidates ++ sixFour012Candidates ++ sixFour016Candidates ++ sixFour020Candidates ++ sixFour024Candidates ++ sixFour028Candidates ++ sixFour032Candidates ++ sixFour036Candidates ++ sixFour040Candidates ++ sixFour044Candidates ++ sixFour048Candidates ++ sixFour052Candidates := rfl
  have cases : pair ∈ sixFour000Candidates ∨
      pair ∈ sixFour004Candidates ∨
      pair ∈ sixFour008Candidates ∨
      pair ∈ sixFour012Candidates ∨
      pair ∈ sixFour016Candidates ∨
      pair ∈ sixFour020Candidates ∨
      pair ∈ sixFour024Candidates ∨
      pair ∈ sixFour028Candidates ∨
      pair ∈ sixFour032Candidates ∨
      pair ∈ sixFour036Candidates ∨
      pair ∈ sixFour040Candidates ∨
      pair ∈ sixFour044Candidates ∨
      pair ∈ sixFour048Candidates ∨
      pair ∈ sixFour052Candidates := by
    simpa only [split, List.mem_append, or_assoc] using found
  rcases cases with in_0 | in_1 | in_2 | in_3 | in_4 | in_5 | in_6 | in_7 | in_8 | in_9 | in_10 | in_11 | in_12 | in_13
  · exact sixFour000_semantics in_0 source target
  · exact sixFour004_semantics in_1 source target
  · exact sixFour008_semantics in_2 source target
  · exact sixFour012_semantics in_3 source target
  · exact sixFour016_semantics in_4 source target
  · exact sixFour020_semantics in_5 source target
  · exact sixFour024_semantics in_6 source target
  · exact sixFour028_semantics in_7 source target
  · exact sixFour032_semantics in_8 source target
  · exact sixFour036_semantics in_9 source target
  · exact sixFour040_semantics in_10 source target
  · exact sixFour044_semantics in_11 source target
  · exact sixFour048_semantics in_12 source target
  · exact sixFour052_semantics in_13 source target


#print axioms exact_ordinary_and_first_six_four

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
