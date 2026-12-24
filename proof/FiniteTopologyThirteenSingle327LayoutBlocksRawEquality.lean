module

public import FiniteTopologyThirteenSingle327LayoutBlocksLengths00
public import FiniteTopologyThirteenSingle327LayoutBlocksLengths01
public import FiniteTopologyThirteenSingle327LayoutBlocksLengths02
public import FiniteTopologyThirteenSingle327LayoutBlocksLengths03

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks

open ObstructionStructure WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

set_option maxRecDepth 45000
set_option maxHeartbeats 0

private theorem layouts_formula (m t k : Nat) :
    layouts m t k = (prefixes m t).flatMap (fun base =>
      (listsNondecreasing (nextMasks base) k).map
        (fun suffix => rowsFromLower (m + t + k) (base ++ suffix))) := rfl

private theorem fixed_render :
    (fun base => (listsNondecreasing (nextMasks base) 7).map
      (fun suffix => rowsFromLower (3 + 2 + 7) (base ++ suffix))) = blockRows := by
  funext base
  rfl

theorem raw_layout_blocks :
    layouts 3 2 7 = (prefixBlock00 ++ (prefixBlock01 ++ (prefixBlock02 ++ (prefixBlock03 ++ (prefixBlock04 ++ (prefixBlock05 ++ (prefixBlock06 ++ (prefixBlock07 ++ (prefixBlock08 ++ (prefixBlock09 ++ (prefixBlock10 ++ (prefixBlock11 ++ (prefixBlock12 ++ (prefixBlock13 ++ (prefixBlock14 ++ (prefixBlock15 ++ (prefixBlock16 ++ (prefixBlock17 ++ prefixBlock18)))))))))))))))))) := by
  have original : prefixes 3 2 = [[0, 0, 0, 3, 3], [0, 0, 0, 3, 5], [0, 0, 0, 3, 6], [0, 0, 0, 3, 7], [0, 0, 0, 3, 15], [0, 0, 0, 5, 3], [0, 0, 0, 5, 5], [0, 0, 0, 5, 6], [0, 0, 0, 5, 7], [0, 0, 0, 5, 15], [0, 0, 0, 6, 3], [0, 0, 0, 6, 5], [0, 0, 0, 6, 6], [0, 0, 0, 6, 7], [0, 0, 0, 6, 15], [0, 0, 0, 7, 3], [0, 0, 0, 7, 5], [0, 0, 0, 7, 6], [0, 0, 0, 7, 7]] := by decide +kernel
  calc
    layouts 3 2 7 = (prefixes 3 2).flatMap blockRows :=
      (layouts_formula 3 2 7).trans (congrArg ((prefixes 3 2).flatMap) fixed_render)
    _ = ([[0, 0, 0, 3, 3], [0, 0, 0, 3, 5], [0, 0, 0, 3, 6], [0, 0, 0, 3, 7], [0, 0, 0, 3, 15], [0, 0, 0, 5, 3], [0, 0, 0, 5, 5], [0, 0, 0, 5, 6], [0, 0, 0, 5, 7], [0, 0, 0, 5, 15], [0, 0, 0, 6, 3], [0, 0, 0, 6, 5], [0, 0, 0, 6, 6], [0, 0, 0, 6, 7], [0, 0, 0, 6, 15], [0, 0, 0, 7, 3], [0, 0, 0, 7, 5], [0, 0, 0, 7, 6], [0, 0, 0, 7, 7]] : List (List Nat)).flatMap blockRows :=
      congrArg (fun xs => xs.flatMap blockRows) original
    _ = _ := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        prefixBlock00, prefixBlock01, prefixBlock02, prefixBlock03, prefixBlock04, prefixBlock05, prefixBlock06, prefixBlock07, prefixBlock08, prefixBlock09, prefixBlock10, prefixBlock11, prefixBlock12, prefixBlock13, prefixBlock14, prefixBlock15, prefixBlock16, prefixBlock17, prefixBlock18]

#print axioms raw_layout_blocks

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks
