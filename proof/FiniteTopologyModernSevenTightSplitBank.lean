module

public import FiniteTopologyModernSevenSameCandidateRejection
public import FiniteTopologyDeepEightElevenSeedForms
public import FiniteTopologyModernSevenTightCaseBank0
public import FiniteTopologyModernSevenTightCaseBank1
public import FiniteTopologyModernSevenTightCaseBank2
public import FiniteTopologyModernSevenTightCaseBank3
public import FiniteTopologyModernSevenTightCaseBank4
public import FiniteTopologyModernSevenTightCaseBank5
public import FiniteTopologyModernSevenTightCaseBank6
public import FiniteTopologyModernSevenTightCaseBank7

@[expose] public section

set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

open Topology DeepEightSeedForms

def seedNeighbours (r : Nat) (mark : Fin 10) : Nat :=
  if mark.val < 3 then extensionAbove 10 (rowsForSeed 7 r) mark
  else extensionBelow 10 (rowsForSeed 7 r) mark

def bitCount10 (mask : Nat) : Nat :=
  (List.range 10).countP (fun i => mask.testBit i)

def exactSplit (neighbours a b : Nat) : Bool :=
  ((a ||| b) == neighbours) && (bitCount10 (a &&& b) == 1) &&
    decide (2 ≤ bitCount10 a) && decide (2 ≤ bitCount10 b)

def splitPairs (r : Nat) (mark : Fin 10) : List (Nat × Nat) :=
  let neighbours := seedNeighbours r mark
  let small := extensionSubmasks neighbours 10
  small.flatMap fun a => (small.filter (exactSplit neighbours a)).map fun b => (a,b)

def splitDescriptor (mark : Fin 10) (mask : Nat) : DownUpDescriptor :=
  if mark.val < 3 then ⟨2 ^ mark.val, mask⟩ else ⟨mask, 2 ^ mark.val⟩

def splitOrderRows (r : Nat) (mark : Fin 10) (masks : Nat × Nat) : Rows :=
  appendDownUp 11 (appendDownUp 10 (rowsForSeed 7 r) (splitDescriptor mark masks.1))
    (splitDescriptor mark masks.2)

def tightBankRow : Fin 32 → Rows := ![TightSplitBank.C00.rows, TightSplitBank.C01.rows, TightSplitBank.C02.rows, TightSplitBank.C03.rows, TightSplitBank.C04.rows, TightSplitBank.C05.rows, TightSplitBank.C06.rows, TightSplitBank.C07.rows, TightSplitBank.C08.rows, TightSplitBank.C09.rows, TightSplitBank.C10.rows, TightSplitBank.C11.rows, TightSplitBank.C12.rows, TightSplitBank.C13.rows, TightSplitBank.C14.rows, TightSplitBank.C15.rows, TightSplitBank.C16.rows, TightSplitBank.C17.rows, TightSplitBank.C18.rows, TightSplitBank.C19.rows, TightSplitBank.C20.rows, TightSplitBank.C21.rows, TightSplitBank.C22.rows, TightSplitBank.C23.rows, TightSplitBank.C24.rows, TightSplitBank.C25.rows, TightSplitBank.C26.rows, TightSplitBank.C27.rows, TightSplitBank.C28.rows, TightSplitBank.C29.rows, TightSplitBank.C30.rows, TightSplitBank.C31.rows]

def tightBankMark : Fin 32 → Fin 12 := ![TightSplitBank.C00.mark, TightSplitBank.C01.mark, TightSplitBank.C02.mark, TightSplitBank.C03.mark, TightSplitBank.C04.mark, TightSplitBank.C05.mark, TightSplitBank.C06.mark, TightSplitBank.C07.mark, TightSplitBank.C08.mark, TightSplitBank.C09.mark, TightSplitBank.C10.mark, TightSplitBank.C11.mark, TightSplitBank.C12.mark, TightSplitBank.C13.mark, TightSplitBank.C14.mark, TightSplitBank.C15.mark, TightSplitBank.C16.mark, TightSplitBank.C17.mark, TightSplitBank.C18.mark, TightSplitBank.C19.mark, TightSplitBank.C20.mark, TightSplitBank.C21.mark, TightSplitBank.C22.mark, TightSplitBank.C23.mark, TightSplitBank.C24.mark, TightSplitBank.C25.mark, TightSplitBank.C26.mark, TightSplitBank.C27.mark, TightSplitBank.C28.mark, TightSplitBank.C29.mark, TightSplitBank.C30.mark, TightSplitBank.C31.mark]

theorem tightBankResult (i : Fin 32) (ord : StrictOrder 12 (tightBankRow i))
    (actual : HasAtlasProfile (ofRows ord (tightBankMark i)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord (tightBankMark i)) slot := by
  fin_cases i
  · exact TightSplitBank.C00.result ord actual
  · exact TightSplitBank.C01.result ord actual
  · exact TightSplitBank.C02.result ord actual
  · exact TightSplitBank.C03.result ord actual
  · exact TightSplitBank.C04.result ord actual
  · exact TightSplitBank.C05.result ord actual
  · exact TightSplitBank.C06.result ord actual
  · exact TightSplitBank.C07.result ord actual
  · exact TightSplitBank.C08.result ord actual
  · exact TightSplitBank.C09.result ord actual
  · exact TightSplitBank.C10.result ord actual
  · exact TightSplitBank.C11.result ord actual
  · exact TightSplitBank.C12.result ord actual
  · exact TightSplitBank.C13.result ord actual
  · exact TightSplitBank.C14.result ord actual
  · exact TightSplitBank.C15.result ord actual
  · exact TightSplitBank.C16.result ord actual
  · exact TightSplitBank.C17.result ord actual
  · exact TightSplitBank.C18.result ord actual
  · exact TightSplitBank.C19.result ord actual
  · exact TightSplitBank.C20.result ord actual
  · exact TightSplitBank.C21.result ord actual
  · exact TightSplitBank.C22.result ord actual
  · exact TightSplitBank.C23.result ord actual
  · exact TightSplitBank.C24.result ord actual
  · exact TightSplitBank.C25.result ord actual
  · exact TightSplitBank.C26.result ord actual
  · exact TightSplitBank.C27.result ord actual
  · exact TightSplitBank.C28.result ord actual
  · exact TightSplitBank.C29.result ord actual
  · exact TightSplitBank.C30.result ord actual
  · exact TightSplitBank.C31.result ord actual

structure SplitRoute where
  masks : Nat × Nat
  model : Fin 32
  labels : Fin 12 → Fin 12

def SplitRoute.check (r : Nat) (mark : Fin 10) (route : SplitRoute) : Bool :=
  (route.labels mark.castSucc.castSucc == tightBankMark route.model) &&
  decide (Function.Injective route.labels) &&
  (List.finRange 12).all (fun a => (List.finRange 12).all (fun b =>
    strict (splitOrderRows r mark route.masks) a b ==
    strict (tightBankRow route.model) (route.labels a) (route.labels b)))

theorem tightBankOrderCheck (i : Fin 32) : orderCheck 12 (tightBankRow i) = true := by
  fin_cases i <;> decide +kernel

theorem splitResult_of_checked_routes {r : Nat} {mark : Fin 10} {entries : List SplitRoute}
    (full : entries.map SplitRoute.masks = splitPairs r mark)
    (valid : entries.all (fun e => e.check r mark) = true)
    {masks : Nat × Nat} (mem : masks ∈ splitPairs r mark)
    (ord : StrictOrder 12 (splitOrderRows r mark masks))
    (actual : HasAtlasProfile (ofRows ord mark.castSucc.castSucc) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord mark.castSucc.castSucc) slot := by
  rw [← full] at mem
  obtain ⟨route,listed,eq⟩ := List.mem_map.mp mem
  subst masks
  have flags := List.all_eq_true.mp valid route listed
  simp only [SplitRoute.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, forall_true_left] at flags
  obtain ⟨⟨fixed, injective⟩, comp⟩ := flags
  let model := orderCheck_sound (tightBankOrderCheck route.model)
  let label := checkedLabeling ord model route.labels injective comp
  have pinned : label mark.castSucc.castSucc = tightBankMark route.model := fixed
  letI : Finite ((ofRows model (tightBankMark route.model)).Point) :=
    inferInstanceAs (Finite (Fin 12))
  have carried : HasAtlasProfile (ofRows model (tightBankMark route.model)) 7 2 7 1 :=
    actual.of_orderIso label pinned
  obtain ⟨slot, labels, correct⟩ := tightBankResult route.model model carried
  refine ⟨slot,labels.trans label.symm,?_⟩
  exact (congrArg label.symm correct).trans (label.symm_apply_eq.mpr pinned.symm)

#print axioms tightBankResult
#print axioms splitResult_of_checked_routes

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
