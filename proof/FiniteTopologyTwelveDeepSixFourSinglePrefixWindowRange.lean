module

public import FiniteTopologyTwelveDeepSixFourSinglePrefixWindows

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour

/-- Combine two adjacent intervals without reducing any checked predicate. -/
theorem sourceWindowJoin {α : Type*} (windows : List α) (check : α → Bool)
    (begin count : Nat)
    (leaf : ((windows.drop begin).take count).all check = true)
    (rest : (windows.drop (begin + count)).all check = true) :
    (windows.drop begin).all check = true := by
  have later : ((windows.drop begin).drop count).all check = true := by
    simpa only [List.drop_drop, Nat.add_comm] using rest
  calc
    (windows.drop begin).all check =
        (((windows.drop begin).take count) ++ ((windows.drop begin).drop count)).all check := by
          rw [List.take_append_drop]
    _ = true := by simp only [List.all_append, leaf, later, Bool.and_self]

#print axioms sourceWindowJoin

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
