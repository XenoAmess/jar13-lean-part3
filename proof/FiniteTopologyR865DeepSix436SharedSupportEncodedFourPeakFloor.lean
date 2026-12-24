module

public import FiniteTopologyR865DeepSix436SharedSupportEncodedGeometry
public import FiniteTopologyR865DeepSix436SharedSupportFourPeakCount
public import FiniteTopologyR865DeepSixOriginalThresholdGeometry

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436

open Topology ObstructionStructure WeakDeletionLevelLayouts
open R490FloorChecks

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

/-- The gate only tests a cap count, keeping the already established
source/target checker intact for other marked labels. -/
theorem floor_of_encoded_repeated_side_with_four_peaks {pair other : Nat} {first : Bool}
    {top : List Nat} (perm : Fin 4 ≃ Fin 4)
    (ord : StrictOrder 13 (rowsFromLower 13 (pairedLowerColumns pair other first ++ top)))
    (fitted : ∀ col ∈ pairedLowerColumns pair other first ++ top, col<128)
    (peaks : (maxima (CategoryOrder ord)).card=6)
    (pairBits : ∀ i : Fin 13, pair.testBit i.val = true ↔ i.val=(perm 0).val ∨ i.val=(perm 1).val)
    (otherBits : ∀ i : Fin 13, other.testBit i.val = true ↔ i.val=(perm 0).val ∨ i.val=(perm 2).val)
    (mark : CategoryOrder ord)
    (position : mark = pairLevelLabels first perm (.inl 1))
    (point : IsWeakPoint mark)
    (before : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6)
    (i : Fin 2)
    (enough : 4 ≤ maximaAboveCount 13 (rowsFromLower 13 (pairedLowerColumns pair other first ++ top))
      (pairLevelLabels first perm (.inr (.inl (.inl i)))))
    {b : Nat} (after : HasCategoricalOpenCover (WithLowerSet {q : CategoryOrder ord // q≠mark}) b) :
    4 ≤ b := by
  let g := layout_from_paired_lower_columns ord fitted peaks perm pairBits otherBits
  have markEq : mark = g.low 1 := position
  subst mark
  have upper : ContractibleSpace (WithUpperSet g.Link) := by
    rcases point with lower | upper
    · obtain ⟨p,_⟩ := (contractible_iff_id_nullhomotopic _).mp lower
      exact (p.ofUpperSet.property.not_ge (g.minimum 1 p.ofUpperSet.property.le)).elim
    · exact upper
  have enough' : 4 ≤ (maximaAbove (g.foot i)).card := by
    change 4 ≤ maximaAboveCount 13 (rowsFromLower 13 (pairedLowerColumns pair other first ++ top)) (g.foot i) at enough
    rwa [maximaAboveCount_eq ord (g.foot i)] at enough
  exact g.floor_of_repeated_support_foot_maximaAbove upper peaks before i enough' after

#print axioms floor_of_encoded_repeated_side_with_four_peaks

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436
