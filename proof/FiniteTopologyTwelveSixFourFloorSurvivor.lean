module

public import FiniteTopologyTwelveSixFourFloorSupport
public import FiniteTopologyMarkedR485ElevenCompressedCore

@[expose] public section
namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Floor
open Topology R485Regrowth.Eleven

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin n))
local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    DecidableEq (CategoryOrder order) := inferInstanceAs (DecidableEq (Fin n))

def survivor {n : Nat} (r : Rows) (mark : Fin n) : Rows :=
  compressedRows r (survivorCoreLabels r mark)

theorem excluded_after_deletion {rows : List Rows} (lower : Denied rows)
    {n : Nat} {r : Rows} (order : StrictOrder n r) (mark : CategoryOrder order)
    (member : survivor r (show Fin n from mark) ∈ rows)
    {w s j : Nat}
    (after : OrderCategoryDepthAt {y : CategoryOrder order // y ≠ mark} w s 4 j) : False := by
  obtain ⟨model, profile⟩ := survivorCoreRows_profile order mark after
  have equal : (survivorCoreLabels r (show Fin n from mark)).length =
      (survivor r (show Fin n from mark)).length := by simp [survivor, compressedRows]
  have impossible {k : Nat} {target : Rows} (len : k = target.length)
      (listed : target ∈ rows) (ord : StrictOrder k target)
      (yes : HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) 4) : False := by
    subst k
    exact lower listed ord yes
  exact impossible equal member model profile.1.1

#print axioms excluded_after_deletion
end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Floor
