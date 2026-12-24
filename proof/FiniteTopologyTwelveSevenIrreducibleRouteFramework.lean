module

public import FiniteTopologyTwelveSevenThreeArchivedRouteFramework
public import FiniteTopologyTwelveSevenIrreducibleCandidatePairs
import all FiniteTopologyTwelveSevenThreeArchivedRouteFramework
import Batteries.Tactic.OpenPrivate

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
open TwelveDeepSevenFour
open private markedIso from FiniteTopologyTwelveSevenThreeArchivedRouteFramework

namespace IrreducibleRoutes


structure Item where
  parent : Rows
  mark : Fin 11
  inserted : DownUpDescriptor
  model : Rows
  labels : List Nat

def checked (e : Item) : Bool :=
  ((_root_.FiniteTopology.TwelveOrdinarySevenBeatfulFirstEndPoints.representatives.any (fun pair => pair.1.row == e.model) && orderCheck 12 e.model) &&
     permutationCheck 12 (appendDownUp 11 e.parent e.inserted) e.model e.labels) &&
     (e.labels[e.mark.val]?.getD 0 == 11)

def Realizes (e : Item) : Prop :=
  ∀ source : StrictOrder 12 (appendDownUp 11 e.parent e.inserted),
    ∃ pair ∈ _root_.FiniteTopology.TwelveOrdinarySevenBeatfulFirstEndPoints.representatives, ∃ model : StrictOrder 12 pair.1.row,
      ∃ iso : CategoryOrder model ≃o CategoryOrder source, iso (Fin.last 11) = e.mark.castSucc

theorem checked_sound {e : Item} (h : checked e = true) : Realizes e := by
  intro source
  simp only [checked, Bool.and_eq_true] at h
  obtain ⟨⟨⟨listed, valid⟩, relabel⟩, fixed⟩ := h
  obtain ⟨pair, mem, eq⟩ := List.any_eq_true.mp listed
  refine ⟨pair, mem, ?_⟩
  rw [beq_iff_eq.mp eq]
  let model := orderCheck_sound valid
  obtain ⟨iso, atMark⟩ := markedIso source model relabel
    (a := e.mark.castSucc) (b := Fin.last 11) (beq_iff_eq.mp fixed)
  have keeps : iso.symm (Fin.last 11) = e.mark.castSucc :=
    (congrArg (fun z : CategoryOrder model => iso.symm z) atMark.symm).trans
      (iso.symm_apply_apply (show CategoryOrder source from e.mark.castSucc))
  exact ⟨model, iso.symm, keeps⟩

theorem checked_all {es : List Item} (h : es.all checked = true) :
    ∀ e ∈ es, Realizes e :=
  fun e mem => checked_sound (List.all_eq_true.mp h e mem)

#print axioms checked_sound
#print axioms checked_all

end IrreducibleRoutes
end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
