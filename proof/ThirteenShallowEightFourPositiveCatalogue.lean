module

public import ThirteenShallowEightFourActual00
public import ThirteenShallowEightFourActual01
public import ThirteenShallowEightSevenAtlas

@[expose] public section

namespace ThirteenShallowEightLowerTargets.Four

open FiniteTopology Topology
open ThirteenShallowEightSeven (signature no_relabel_of_signature_ne markedRows_relabel_of_orderIso)

set_option maxHeartbeats 0
set_option maxRecDepth 26000
set_option exponentiation.threshold 10000

def rows : List Rows :=
  [FourPositives.Q000.source0Rows,FourPositives.Q001.source0Rows,FourPositives.Q002.source0Rows,
   FourPositives.Q003.source0Rows,FourPositives.Q004.source0Rows,FourPositives.Q005.source0Rows]

theorem row_count : rows.length = 6 := rfl

theorem each_row_realized {r : Rows} (listed : r ∈ rows) :
    ∃ ord : StrictOrder 13 r, MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord 12) 8 1 4 1 ∧
      NoSameColorBeat (fun z : CategoryOrder ord => z = (show CategoryOrder ord from (12 : Fin 13))) := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨FourPositives.Q000.source0Order,FourPositives.Q000.actual_profile,FourPositives.Q000.marked_irreducible⟩
  · exact ⟨FourPositives.Q001.source0Order,FourPositives.Q001.actual_profile,FourPositives.Q001.marked_irreducible⟩
  · exact ⟨FourPositives.Q002.source0Order,FourPositives.Q002.actual_profile,FourPositives.Q002.marked_irreducible⟩
  · exact ⟨FourPositives.Q003.source0Order,FourPositives.Q003.actual_profile,FourPositives.Q003.marked_irreducible⟩
  · exact ⟨FourPositives.Q004.source0Order,FourPositives.Q004.actual_profile,FourPositives.Q004.marked_irreducible⟩
  · exact ⟨FourPositives.Q005.source0Order,FourPositives.Q005.actual_profile,FourPositives.Q005.marked_irreducible⟩

theorem unique_signatures : (rows.map signature).Nodup := by decide +kernel

theorem pairwise_nonisomorphic : rows.Pairwise (fun a b =>
    ∀ (left : StrictOrder 13 a) (right : StrictOrder 13 b),
      ¬ ∃ iso : CategoryOrder left ≃o CategoryOrder right,
        iso (show CategoryOrder left from (12 : Fin 13)) = (show CategoryOrder right from (12 : Fin 13))) := by
  have separates : rows.Pairwise (fun a b => signature a ≠ signature b) := List.pairwise_map.mp unique_signatures
  apply separates.imp
  intro a b unequal left right
  rintro ⟨iso,pin⟩
  exact no_relabel_of_signature_ne unequal (markedRows_relabel_of_orderIso left right iso pin)

#print axioms row_count
#print axioms each_row_realized
#print axioms pairwise_nonisomorphic

end ThirteenShallowEightLowerTargets.Four
