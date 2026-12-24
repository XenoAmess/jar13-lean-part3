module

public import FiniteTopologyLSMarkedThirteenDualOneOutsiderModernModels
public import FiniteTopologyLSMarkedThirteenDualPathModernAtlasSupport
public import FiniteTopologyLSMarkedThirteenDualPathModernFrameChecks

@[expose] public section

/-! Finite checking of the two singleton-outsider orientations. -/

namespace FiniteTopology.MarkedOrder.ThirteenDualOneOutsider

open Topology ThirteenDualPath

inductive Disposition where
  | upBeat (point dominator : Fin 13)
  | downBeat (point dominator : Fin 13)
  | model (position : Nat)

def dispositionCheck (r : Rows) (p : Fin 13) : Disposition → Bool
  | .upBeat y d =>
    (y != p) && (d != p) && strict r y d &&
      (List.finRange 13).all fun k => !strict r y k || d == k || strict r d k
  | .downBeat y d =>
    (y != p) && (d != p) && strict r d y &&
      (List.finRange 13).all fun k => !strict r k y || k == d || strict r k d
  | .model index =>
    match singleLinkModels[index]? with
    | none => false
    | some e => decide (OneLinkEvidence.rows e.evidence = r ∧ OneLinkEvidence.pin e.evidence = p)

theorem disposition_sound {P : Type*} [PartialOrder P] {x : P}
    {r : Rows} (order : StrictOrder 13 r) (p : Fin 13)
    (iso : CategoryOrder order ≃o P) (pin : iso p = x)
    (clean : NoSameColorBeat (fun z : P => z = x))
    {witness : Disposition} (verified : dispositionCheck r p witness = true) :
    ∃ e : VerifiedOneLinkEvidence, OneLinkEvidence.rows e.evidence = r ∧
      OneLinkEvidence.pin e.evidence = p := by
  have relates (y d : Fin 13) : strict r y d = true ↔ iso y < iso d := iso.lt_iff_lt.symm
  have away (k : Fin 13) (different : k ≠ p) : iso k ≠ x :=
    fun equal => different (iso.injective (equal.trans pin.symm))
  cases witness with
  | upBeat y d =>
    obtain ⟨⟨⟨otherY,otherD⟩,edge⟩,bounds⟩ := by
      simpa only [dispositionCheck,Bool.and_eq_true] using verified
    apply False.elim ((noSameColorBeat_mark_iff x).mp clean (iso y) (iso d)
      (away y (bne_iff_ne.mp otherY)) (away d (bne_iff_ne.mp otherD)) (Or.inl ⟨(relates y d).mp edge,?_⟩))
    intro w strict
    obtain ⟨k,rfl⟩ := iso.surjective w
    let k' : Fin 13 := k
    have branch := List.all_eq_true.mp bounds k' (List.mem_finRange k')
    have entered := (relates y k').mpr strict
    have next : d = k' ∨ FiniteTopology.strict r d k' = true := by simpa [entered] using branch
    exact next.elim (fun h => (congrArg iso h).le) (fun h => ((relates d k').mp h).le)
  | downBeat y d =>
    obtain ⟨⟨⟨otherY,otherD⟩,edge⟩,bounds⟩ := by
      simpa only [dispositionCheck,Bool.and_eq_true] using verified
    apply False.elim ((noSameColorBeat_mark_iff x).mp clean (iso y) (iso d)
      (away y (bne_iff_ne.mp otherY)) (away d (bne_iff_ne.mp otherD)) (Or.inr ⟨(relates d y).mp edge,?_⟩))
    intro w strict
    obtain ⟨k,rfl⟩ := iso.surjective w
    let k' : Fin 13 := k
    have branch := List.all_eq_true.mp bounds k' (List.mem_finRange k')
    have entered := (relates k' y).mpr strict
    have next : k' = d ∨ FiniteTopology.strict r k' d = true := by simpa [entered] using branch
    exact next.elim (fun h => (congrArg iso h).le) (fun h => ((relates k' d).mp h).le)
  | model index =>
    cases indexed : singleLinkModels[index]? with
    | none => simp [dispositionCheck,indexed] at verified
    | some e => exact ⟨e, by simpa [dispositionCheck,indexed] using verified⟩

def oneFrame (l u : Nat) (small large : Rows) : List Rows :=
  (ideals l small).flatMap fun down => (ideals u large).map (rows l u small large down)

theorem attachment_mem {l u : Nat} {small large : Rows} {down up : Nat}
    (below : down ∈ ideals l small) (above : up ∈ ideals u large) :
    rows l u small large down up ∈ oneFrame l u small large :=
  List.mem_flatMap.mpr ⟨down,below,List.mem_map.mpr ⟨up,above,rfl⟩⟩

def frameVerified (frame : List Rows) (pin : Fin 13) (evidence : List Disposition) : Bool :=
  (frame.length == evidence.length) &&
    (frame.zip evidence).all fun entry => dispositionCheck entry.1 pin entry.2

theorem frameVerified_sound {frame : List Rows} {p : Fin 13} {evidence : List Disposition}
    (verified : frameVerified frame p evidence = true)
    {P : Type*} [PartialOrder P] {x : P} {r : Rows} (listed : r ∈ frame)
    (order : StrictOrder 13 r) (iso : CategoryOrder order ≃o P) (pin : iso p = x)
    (clean : NoSameColorBeat (fun z : P => z = x))
    {a i b j : Nat} (before : EndpointAt P a i) (after : EndpointAt {y : P // y ≠ x} b j) :
    (a,i) = (b,j) := by
  obtain ⟨length,test⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨index,bound,raw⟩ := List.mem_iff_getElem.mp listed
  have available : index < evidence.length := (beq_iff_eq.mp length) ▸ bound
  have pair : (frame.zip evidence)[index]? = some (r,evidence[index]) :=
    List.getElem?_zip_eq_some.mpr ⟨by simpa [List.getElem?_eq_getElem bound] using congrArg some raw,
      List.getElem?_eq_getElem available⟩
  have checked := List.all_eq_true.mp test _ (List.mem_of_getElem? pair)
  obtain ⟨model,sameRow,samePin⟩ := disposition_sound order p iso pin clean checked
  revert order iso pin
  cases sameRow
  intro order iso pin
  exact OneLinkEvidence.diagonal model.verified order iso
    ((congrArg iso samePin).trans pin) before after

#print axioms disposition_sound
#print axioms frameVerified_sound

end FiniteTopology.MarkedOrder.ThirteenDualOneOutsider
