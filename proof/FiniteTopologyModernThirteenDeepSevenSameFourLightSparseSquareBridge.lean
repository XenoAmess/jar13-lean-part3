module

public import FiniteTopologyModernThirteenDeepSevenSameFourLightSparseSquareArithmetic
public import FiniteTopologyModernThirteenDeepSevenSameFourSingleEdgeSquares

@[expose] public section

namespace FiniteTopology.SparseSquareArithmetic

open Topology MarkedOrder TwelveDeepSevenEndpoints

abbrev Square.toCertificate {n : Nat} (e : Square n) : SingleEdgeSquare n :=
  ⟨e.low,e.otherLow,e.edgeLow,e.edgeHigh⟩

private theorem parity (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) =
      decide (binaryWeight a - binaryWeight b - binaryWeight c + binaryWeight d ≠ 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem Square.check_eq {n : Nat} (entry : Square n) (row : SparseSquareArithmetic.Rows) (a b : Fin n) :
    entry.check row a b = entry.toCertificate.check row a b := by
  have edge (x y : Fin n) : SparseSquareArithmetic.strict row x y = FiniteTopology.strict row x y := rfl
  cases entry
  simp only [Square.check,SingleEdgeSquare.check,edge,Square.weight,
    SingleEdgeSquare.weight,parity]
  first | rfl | (congr 1 <;> (first | rfl | exact decide_eq_decide.mpr Iff.rfl))

/-- The arithmetic checker validates all the data consumed by the topological obstruction. -/
theorem Row.denies {n : Nat} (entry : Row n) (markedOrder : StrictOrder n entry.rows)
    (checked : entry.check = true) :
    ¬ HasCategoricalOpenCover (WithLowerSet (CategoryOrder markedOrder)) 4 := by
  apply no_cover_below_single_edge_squares markedOrder entry.tips.get
    (fun i j => ((entry.squares.get i).get j).toCertificate) _ (by decide)
  simpa only [Row.check,Square.check_eq] using checked

#print axioms Square.check_eq
#print axioms Row.denies

end FiniteTopology.SparseSquareArithmetic