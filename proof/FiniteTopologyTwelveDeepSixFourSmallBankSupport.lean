module

public import FiniteTopologyTwelveDeepSixFourResidualSourceFails
public import FiniteTopologyLSCategoricalPieces

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFourResidualCoverage

open Topology

structure SmallBankWitness where
  row : Rows
  pieces : List CategoricalPiece

def SmallBankWitness.check (witness : SmallBankWitness) : Bool :=
  ((decide (0 < witness.row.length) && decide (0 < witness.pieces.length)) &&
      decide (witness.pieces.length ≤ 5)) &&
    checkCategoricalPieces witness.row.length witness.row witness.pieces

theorem smallBankOfWitnesses {entries : List SmallBankWitness}
    (certified : entries.all SmallBankWitness.check = true) :
    FixedSmallCoverBank 5 (entries.map SmallBankWitness.row) := by
  intro n row order width member
  obtain ⟨witness, listed, rfl⟩ := List.mem_map.mp member
  subst n
  have ⟨sizes, charts⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp certified witness listed)
  have ⟨nonemptyPositive, bound⟩ := Bool.and_eq_true_iff.mp sizes
  have ⟨nonempty, positive⟩ := Bool.and_eq_true_iff.mp nonemptyPositive
  let : Nonempty (CategoryOrder order) := ⟨⟨0, of_decide_eq_true nonempty⟩⟩
  exact (checkCategoricalPieces_sound order charts).extend
    (of_decide_eq_true positive) (of_decide_eq_true bound)

theorem appendSmallCoverBank {left right : List Rows}
    (leftBank : FixedSmallCoverBank 5 left) (rightBank : FixedSmallCoverBank 5 right) :
    FixedSmallCoverBank 5 (left ++ right) := by
  intro n row order length member
  rcases List.mem_append.mp member with listed | listed
  · exact leftBank order length listed
  · exact rightBank order length listed

#print axioms smallBankOfWitnesses
#print axioms appendSmallCoverBank

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFourResidualCoverage
