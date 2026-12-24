module

public import ThirteenShallowEightSevenAtlas
public import ThirteenShallowEightSixPositiveRows00
public import ThirteenShallowEightSixPositiveRows01
public import ThirteenShallowEightSixPositiveRows02
public import ThirteenShallowEightSixPositiveRows03
public import ThirteenShallowEightSixPositiveRows04

@[expose] public section

namespace ThirteenShallowEightLowerTargets.Six

open FiniteTopology Topology
open ThirteenShallowEightSeven (signature no_relabel_of_signature_ne markedRows_relabel_of_orderIso)

set_option maxHeartbeats 0
set_option maxRecDepth 24000

def rows : List Rows := Rows00.rows ++ Rows01.rows ++ Rows02.rows ++ Rows03.rows ++ Rows04.rows
def keys : List Nat := Rows00.keys ++ Rows01.keys ++ Rows02.keys ++ Rows03.keys ++ Rows04.keys

theorem row_count : rows.length = 36 := by decide +kernel

theorem all_signatures : rows.map signature = keys := by
  simp only [rows,keys,List.map_append,Rows00.signature_values, Rows01.signature_values, Rows02.signature_values, Rows03.signature_values, Rows04.signature_values]

theorem unique_signatures : (rows.map signature).Nodup := by
  rw [all_signatures]
  decide +kernel

theorem pairwise_nonisomorphic : rows.Pairwise (fun a b =>
    ∀ (left : StrictOrder 13 a) (right : StrictOrder 13 b),
      ¬ ∃ iso : CategoryOrder left ≃o CategoryOrder right,
        iso (show CategoryOrder left from (12 : Fin 13)) = (show CategoryOrder right from (12 : Fin 13))) := by
  have separates : rows.Pairwise (fun a b => signature a ≠ signature b) := List.pairwise_map.mp unique_signatures
  apply separates.imp
  intro a b unequal left right
  rintro ⟨iso,mark⟩
  exact no_relabel_of_signature_ne unequal (markedRows_relabel_of_orderIso left right iso mark)

#print axioms row_count
#print axioms pairwise_nonisomorphic

end ThirteenShallowEightLowerTargets.Six
