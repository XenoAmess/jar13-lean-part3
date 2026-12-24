module

public import FiniteTopologyTwelveShallowEightLabeling
public import FiniteTopologyModernSharpDropProof

public section

/-! Exact marked representatives for the ordinary-eight shallow twelve-point transitions. -/

namespace FiniteTopology.MarkedOrder.ShallowEight

open Topology

private theorem covers (slot : Fin 3) (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) (profile : HasAtlasProfile M 8 1 (slot.val + 5) 1) :
    ∃ iso : CategoryOrder (order slot) ≃o M.Point, iso (Fin.last 11) = M.mark := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  have drop : slot.val + 5 < 8 := by have := slot.isLt; omega
  obtain ⟨_, _, connected, actual⟩ := profile
  obtain ⟨weak, before, after⟩ := actual.holds
  obtain ⟨iso, pin⟩ := strict_weakDeletion_add_four_marked_orderIso_canonical
    (P := M.Point) weak M.mark ((orderComponentCount_eq_one_iff_connected M.mark).mp connected)
    (by decide) drop before.1 after.1 (by omega)
  refine ⟨(labeling slot).symm.trans iso, ?_⟩
  change iso ((labeling slot).symm (Fin.last 11)) = M.mark
  rw [← labeling_mark slot, (labeling slot).symm_apply_apply, pin]

private theorem witness (slot : Fin 3) :
    ∃ M : MarkedOrder.{0}, Nat.card M.Point = 12 ∧ HasAtlasProfile M 8 1 (slot.val + 5) 1 := by
  have largest : sizes slot 0 = slot.val + 4 := by
    fin_cases slot <;> decide
  have bounded : ∀ i, sizes slot i ≤ slot.val + 4 := by
    intro i
    fin_cases slot <;> fin_cases i <;> decide
  have sum : ∑ i, sizes slot i = 7 := by
    fin_cases slot <;> decide
  have room : slot.val + 4 < ∑ i, sizes slot i := by rw [sum]; omega
  have equality : slot.val + 4 + 1 = slot.val + 5 := by omega
  have known : ConnectedWeakTwoShallowDropAt 12 8 (slot.val + 5) := by
    simpa only [sum, WeakTwoIncidenceBlock.apexCount, equality] using
      WeakTwoIncidenceBlock.transition (sizes slot) 0 largest bounded (by omega) room
  obtain ⟨P, order, enum, deq, mark, size, connected, weak, before, after⟩ := known
  have drop : slot.val + 5 < 8 := by have := slot.isLt; omega
  have nonTwo : slot.val + 5 ≠ 2 := by omega
  exact ⟨⟨P, order, mark⟩, size,
    fun eq => (Nat.ne_of_gt drop) (congrArg Prod.fst eq), inferInstance,
    orderComponentCount_eq_one_of_connected mark connected, enum, deq, weak, before,
    by simpa only [if_neg nonTwo] using after⟩

theorem each_row_realized (slot : Fin 3) :
    HasAtlasProfile (ofRows (order slot) (Fin.last 11)) 8 1 (slot.val + 5) 1 := by
  obtain ⟨M, size, profile⟩ := witness slot
  have saved := profile
  obtain ⟨_, finite, _⟩ := profile
  letI : Finite M.Point := finite
  obtain ⟨iso, pin⟩ := covers slot M size saved
  have back : iso.symm M.mark = Fin.last 11 := iso.symm_apply_eq.mpr pin.symm
  letI : Finite (ofRows (order slot) (Fin.last 11)).Point := inferInstanceAs (Finite (Fin 12))
  exact saved.of_orderIso (N := ofRows (order slot) (Fin.last 11)) iso.symm back

/-- For every finite actual marked source of size twelve, the specified
profile holds exactly when its order and mark match the explicit row. -/
theorem exact_twelve (slot : Fin 3) (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) :
    HasAtlasProfile M 8 1 (slot.val + 5) 1 ↔
      ∃ iso : CategoryOrder (order slot) ≃o M.Point, iso (Fin.last 11) = M.mark := by
  refine ⟨covers slot M size, ?_⟩
  rintro ⟨iso, pin⟩
  exact (each_row_realized slot).of_orderIso iso pin

#print axioms each_row_realized
#print axioms exact_twelve

end FiniteTopology.MarkedOrder.ShallowEight
