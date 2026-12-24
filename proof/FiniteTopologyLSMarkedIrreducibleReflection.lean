module

public import FiniteTopologyLSMarkedThirteenOneSideFiveSixPositiveShape
public import FiniteTopologyModernMarkedCatalogue

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

theorem rowMarkedIrreducible_complete {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    (irreducible : NoSameColorBeat (fun z : CategoryOrder order => z = (show CategoryOrder order from mark))) :
    rowMarkedIrreducible r mark = true := by
  apply List.all_eq_true.mpr
  intro x _
  apply List.all_eq_true.mpr
  intro y _
  by_cases xMark : x = mark
  · simp [xMark]
  by_cases yMark : y = mark
  · simp [yMark]
  change ((x == mark) || (y == mark) || !rowBeatPair r x y) = true
  rw [beq_eq_false_iff_ne.mpr xMark,beq_eq_false_iff_ne.mpr yMark]
  simp only [Bool.false_or,Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro checked
  apply (noSameColorBeat_mark_iff (show CategoryOrder order from mark)).mp irreducible
    (show CategoryOrder order from x) (show CategoryOrder order from y) xMark yMark
  rcases Bool.or_eq_true_iff.mp checked with up | down
  · obtain ⟨edge,bound⟩ := Bool.and_eq_true_iff.mp up
    refine Or.inl ⟨edge,fun z above => ?_⟩
    let j : Fin 13 := z
    have atJ := List.all_eq_true.mp bound j (List.mem_finRange j)
    change strict r x j = true at above
    have near : (y == j || strict r y j) = true := by
      simpa only [above,Bool.not_true,Bool.false_or] using atJ
    rcases Bool.or_eq_true_iff.mp near with eq | rel
    · exact Or.inl (beq_iff_eq.mp eq)
    · exact Or.inr rel
  · obtain ⟨edge,bound⟩ := Bool.and_eq_true_iff.mp down
    refine Or.inr ⟨edge,fun z below => ?_⟩
    let j : Fin 13 := z
    have atJ := List.all_eq_true.mp bound j (List.mem_finRange j)
    change strict r j x = true at below
    have near : (j == y || strict r j y) = true := by
      simpa only [below,Bool.not_true,Bool.false_or] using atJ
    rcases Bool.or_eq_true_iff.mp near with eq | rel
    · exact Or.inl (beq_iff_eq.mp eq)
    · exact Or.inr rel

theorem rowMarkedIrreducible_iff {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13) :
    rowMarkedIrreducible r mark = true ↔
      NoSameColorBeat (fun z : CategoryOrder order => z = (show CategoryOrder order from mark)) :=
  ⟨rowMarkedIrreducible_sound order mark, rowMarkedIrreducible_complete order mark⟩

theorem rowMarkedIrreducible_of_markedIso {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    {M : MarkedOrder.{0}} (same : MarkedIsomorphic (ofRows order mark) M)
    (irreducible : NoSameColorBeat (fun z : M.Point => z = M.mark)) :
    rowMarkedIrreducible r mark = true :=
  rowMarkedIrreducible_complete order mark (same.noSameColorBeat_iff.mpr irreducible)

#print axioms rowMarkedIrreducible_iff
#print axioms rowMarkedIrreducible_of_markedIso

end FiniteTopology.MarkedOrder.ThirteenOneSide
