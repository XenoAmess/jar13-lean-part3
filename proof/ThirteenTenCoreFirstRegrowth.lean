module

public import ThirteenTenCoreRegrowthShard0
public import ThirteenTenCoreRegrowthShard1
public import ThirteenTenCoreRegrowthShard2
public import ThirteenTenCoreRegrowthShard3
public import ThirteenTenCoreRegrowthShard4
public import ThirteenTenCoreRegrowthShard5
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenTenCore.FirstRegrowth

open FiniteTopology

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem raw_count : (beatInsertionDescriptors 10 seed).length = 554 := by decide +kernel
theorem prototypes_count : representatives.size = 14 := by decide +kernel
theorem order_bank : representatives.toList.all (orderCheck 11) = true := by decide +kernel

theorem checked (i : Fin 6) :
    (((beatInsertionDescriptors 10 seed).drop (96*i.val)).take (min 96 (554 - 96*i.val))).all accepts = true := by
  fin_cases i
  · exact verified0
  · exact verified1
  · exact verified2
  · exact verified3
  · exact verified4
  · exact verified5

theorem accepts_of_valid {d : DownUpDescriptor} (given : d ∈ beatInsertionDescriptors 10 seed) :
    accepts d = true := by
  obtain ⟨i, listed⟩ := ThirteenNoBeatLayout.mem_take_drop96 given
  have six : (((beatInsertionDescriptors 10 seed).length + 95) / 96) = 6 := by simp [raw_count]
  let k := Fin.cast six i
  exact List.all_eq_true.mp (checked k) d (by simpa only [k,Fin.val_cast,raw_count] using listed)

theorem representative_of_first_regrowth {d : DownUpDescriptor}
    (given : d ∈ beatInsertionDescriptors 10 seed) (ord : StrictOrder 11 (appendDownUp 10 seed d)) :
    ∃ row ∈ representatives, ∃ repOrder : StrictOrder 11 row,
      Nonempty (CategoryOrder ord ≃o CategoryOrder repOrder) := by
  have ok := accepts_of_valid given
  cases hit : representatives[chooseIndex d]? with
  | none => simp [accepts,hit] at ok
  | some row =>
    have agrees : CoordinatesPreserve (appendDownUp 10 seed d) row (choosePermutation d) :=
      of_decide_eq_true (by simpa [accepts,hit] using ok)
    have member : row ∈ representatives := Array.mem_iff_getElem?.mpr ⟨_,hit⟩
    have indexed : row ∈ representatives.toList := by simpa using member
    let repOrder : StrictOrder 11 row := orderCheck_sound (List.all_eq_true.mp order_bank row indexed)
    exact ⟨row,member,repOrder,⟨isomorphism_of_coordinates ord repOrder agrees⟩⟩

#print axioms representative_of_first_regrowth

end ThirteenTenCore.FirstRegrowth
