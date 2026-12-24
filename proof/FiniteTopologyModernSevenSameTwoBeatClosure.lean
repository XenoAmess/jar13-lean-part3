module

public import FiniteTopologyModernSevenSameTwoBeatNormalForm
public import FiniteTopologyModernSevenTightAllNumeric

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

open Topology DeepEightSeedForms

private theorem numeric_split_to_actual (M : MarkedOrder.{0}) [Finite M.Point]
    (actual : HasAtlasProfile M 7 2 7 1) {r : Nat} (lo : 5 ≤ r) (hi : r ≤ 7)
    (mark : Fin 10) {masks : Nat × Nat} (mem : masks ∈ splitPairs r mark)
    (ord : StrictOrder 12 (splitOrderRows r mark masks))
    (label : CategoryOrder ord ≃o M.Point) (pinned : label mark.castSucc.castSucc = M.mark) :
    ∃ slot, Represents M slot := by
  letI : Finite ((ofRows ord mark.castSucc.castSucc).Point) :=
    inferInstanceAs (Finite (Fin 12))
  have inverse : label.symm M.mark = mark.castSucc.castSucc :=
    label.symm_apply_eq.mpr pinned.symm
  have encoded : HasAtlasProfile (ofRows ord mark.castSucc.castSucc) 7 2 7 1 :=
    actual.of_orderIso label.symm inverse
  obtain ⟨slot, model, pin⟩ := all_numeric_deep_seven_splits lo hi mark mem ord encoded
  exact ⟨slot,model.trans label,(congrArg label pin).trans pinned⟩

/-- The two-ordinary-beat branch consists of the designated marked rows. -/
theorem same_seven_two_beat_covered (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point = 12) (actual : HasAtlasProfile M 7 2 7 1)
    (y : M.Point) (first : UpBeat y ∨ DownBeat y)
    (oldZ : {p : M.Point // p ≠ y}) (second : UpBeat oldZ ∨ DownBeat oldZ) :
    ∃ slot, Represents M slot := by
  obtain ⟨r,lo,hi,mark,masks,mem,ord,label,pinned⟩ :=
    twelve_deep_seven_two_beat_rows M size actual y first oldZ second
  exact numeric_split_to_actual M actual lo hi mark mem ord label pinned

#print axioms same_seven_two_beat_covered

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
