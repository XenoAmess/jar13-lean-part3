module

public import FiniteTopologyLSMarkedThirteenOneSideFiveSixGeometry
public import FiniteTopologyLSMarkedThirteenDualPathArithmetic

@[expose] public section

/-! Checked finite routing of singleton-outsider attachments to marked representatives. -/

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath
open ThirteenDualPath.Arithmetic (coordinate)
open ThirteenDualOneOutsider (ideals rows)

def relabelCheck (read : Fin 13 → Fin 13 → Bool) (target : Rows) (p q : Fin 13) (permutation : List Nat) : Bool :=
  (permutation.length == 13) && permutation.all (· < 13) &&
    (coordinate permutation p == q) &&
    (List.finRange 13).all fun i =>
      (List.finRange 13).all fun j =>
        ((coordinate permutation i == coordinate permutation j) == (i == j)) &&
          (read i j == strict target (coordinate permutation i) (coordinate permutation j))

theorem relabelCheck_sound {raw target : Rows} {p q : Fin 13} {permutation : List Nat}
    (rawOrder : StrictOrder 13 raw) (targetOrder : StrictOrder 13 target)
    (verified : relabelCheck (fun i j => strict raw i j) target p q permutation = true) :
    ∃ relabel : CategoryOrder rawOrder ≃o CategoryOrder targetOrder, relabel p = q := by
  obtain ⟨⟨⟨_,_⟩,marked⟩,matrix⟩ := by
    simpa only [relabelCheck,Bool.and_eq_true] using verified
  have pair i j :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp
      (List.all_eq_true.mp matrix i (List.mem_finRange i)) j (List.mem_finRange j))
  have inj : Function.Injective (coordinate permutation) := by
    intro i j same
    have compares := beq_iff_eq.mp (pair i j).1
    exact beq_iff_eq.mp (by simpa [same] using compares.symm)
  let e := Equiv.ofBijective (coordinate permutation) ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have pinned : coordinate permutation p = q := beq_iff_eq.mp marked
  refine ⟨⟨e,?_⟩,pinned⟩
  intro i j
  let i' : Fin 13 := i
  let j' : Fin 13 := j
  change (coordinate permutation i' = coordinate permutation j' ∨
    strict target (coordinate permutation i') (coordinate permutation j') = true) ↔
     (i' = j' ∨ strict raw i' j' = true)
  rw [show coordinate permutation i' = coordinate permutation j' ↔ i' = j' from
    ⟨fun same => inj same,congrArg _⟩, beq_iff_eq.mp (pair i' j').2]

inductive AttachmentDisposition where
  | upBeat (point dominator : Fin 13)
  | downBeat (point dominator : Fin 13)
  | route (index : Nat) (permutation : List Nat)

def AttachmentDisposition.checkEdge (models : List (Fin 13 × Rows))
    (read : Fin 13 → Fin 13 → Bool) (p : Fin 13) : AttachmentDisposition → Bool
  | .upBeat y d =>
    (y != p) && (d != p) && read y d &&
      (List.finRange 13).all fun k => !read y k || d == k || read d k
  | .downBeat y d =>
    (y != p) && (d != p) && read d y &&
      (List.finRange 13).all fun k => !read k y || k == d || read k d
  | .route index permutation =>
    match models[index]? with
    | none => false
    | some (q,target) => orderCheck 13 target && relabelCheck read target p q permutation

def AttachmentDisposition.check (models : List (Fin 13 × Rows))
    (r : Rows) (p : Fin 13) (proof : AttachmentDisposition) : Bool :=
  proof.checkEdge models (fun i j => strict r i j) p

def ActualAttachment (M : MarkedOrder.{0}) (models : List (Fin 13 × Rows)) : Prop :=
  ∃ entry ∈ models, ∃ model : StrictOrder 13 entry.2,
    ∃ relabel : CategoryOrder model ≃o M.Point, relabel entry.1 = M.mark

theorem AttachmentDisposition.sound {models : List (Fin 13 × Rows)} {M : MarkedOrder.{0}}
    {r : Rows} (order : StrictOrder 13 r) (p : Fin 13)
    (iso : CategoryOrder order ≃o M.Point) (pin : iso p = M.mark)
    (clean : NoSameColorBeat (fun z : M.Point => z = M.mark))
    {witness : AttachmentDisposition} (verified : witness.check models r p = true) :
    ActualAttachment M models := by
  have relates (y d : Fin 13) : strict r y d = true ↔ iso y < iso d := iso.lt_iff_lt.symm
  have away (k : Fin 13) (different : k ≠ p) : iso k ≠ M.mark :=
    fun equal => different (iso.injective (equal.trans pin.symm))
  cases witness with
  | upBeat y d =>
    obtain ⟨⟨⟨otherY,otherD⟩,edge⟩,bounds⟩ := by
      simpa only [AttachmentDisposition.check,AttachmentDisposition.checkEdge,Bool.and_eq_true] using verified
    apply False.elim ((noSameColorBeat_mark_iff M.mark).mp clean (iso y) (iso d)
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
      simpa only [AttachmentDisposition.check,AttachmentDisposition.checkEdge,Bool.and_eq_true] using verified
    apply False.elim ((noSameColorBeat_mark_iff M.mark).mp clean (iso y) (iso d)
      (away y (bne_iff_ne.mp otherY)) (away d (bne_iff_ne.mp otherD)) (Or.inr ⟨(relates d y).mp edge,?_⟩))
    intro w strict
    obtain ⟨k,rfl⟩ := iso.surjective w
    let k' : Fin 13 := k
    have branch := List.all_eq_true.mp bounds k' (List.mem_finRange k')
    have entered := (relates k' y).mpr strict
    have next : k' = d ∨ FiniteTopology.strict r k' d = true := by simpa [entered] using branch
    exact next.elim (fun h => (congrArg iso h).le) (fun h => ((relates k' d).mp h).le)
  | route index permutation =>
    cases indexed : models[index]? with
    | none => simp [AttachmentDisposition.check,AttachmentDisposition.checkEdge,indexed] at verified
    | some entry =>
      obtain ⟨lawful,permutes⟩ := by
        simpa only [AttachmentDisposition.check,AttachmentDisposition.checkEdge,indexed,Bool.and_eq_true] using verified
      let model := orderCheck_sound lawful
      obtain ⟨toModel,marked⟩ := relabelCheck_sound order model permutes
      exact ⟨entry,List.mem_of_getElem? indexed,model,toModel.symm.trans iso,
        (congrArg iso (toModel.symm_apply_eq.mpr marked.symm)).trans pin⟩

def attachmentGrid (l u : Nat) (small large : Rows) : List (Nat × Nat) :=
  (ideals l small).flatMap fun down => (ideals u large).map (down, ·)

theorem mem_attachmentGrid {l u : Nat} {small large : Rows} {down up : Nat}
    (below : down ∈ ideals l small) (above : up ∈ ideals u large) :
    (down,up) ∈ attachmentGrid l u small large :=
  List.mem_flatMap.mpr ⟨down,below,List.mem_map.mpr ⟨up,above,rfl⟩⟩

def attachmentEdge {l u : Nat} (size : l+1+u+1 = 13) (small large : Rows)
    (selection : Nat × Nat) (i j : Fin 13) : Bool :=
  ThirteenDualOneOutsider.relation small large selection.1 selection.2
    ((ThirteenDualOneOutsider.place l u).symm (Fin.cast size.symm i))
    ((ThirteenDualOneOutsider.place l u).symm (Fin.cast size.symm j))

theorem attachmentEdge_eq {l u : Nat} (size : l+1+u+1 = 13) (small large : Rows)
    (selection : Nat × Nat) :
    attachmentEdge size small large selection = fun (i j : Fin 13) =>
      strict (rows l u small large selection.1 selection.2) i j := by
  funext i j
  exact (ThirteenDualOneOutsider.strict_rows small large selection.1 selection.2
    (Fin.cast size.symm i) (Fin.cast size.symm j)).symm

def gridCheck (models : List (Fin 13 × Rows)) {l u : Nat} (size : l+1+u+1 = 13)
    (small large : Rows) (pin : Fin 13) (proofs : List AttachmentDisposition) : Bool :=
  let grid := attachmentGrid l u small large
  (grid.length == proofs.length) &&
    (grid.zip proofs).all fun entry =>
      entry.2.checkEdge models (attachmentEdge size small large entry.1) pin

theorem gridCheck_sound {models : List (Fin 13 × Rows)} {l u : Nat} {p : Fin 13}
    {small large : Rows} {proofs : List AttachmentDisposition} {selection : Nat × Nat}
    (size : l+1+u+1 = 13) (verified : gridCheck models size small large p proofs = true)
    {M : MarkedOrder.{0}} (listed : selection ∈ attachmentGrid l u small large)
    (order : StrictOrder 13 (rows l u small large selection.1 selection.2))
    (iso : CategoryOrder order ≃o M.Point)
    (pin : iso p = M.mark) (clean : NoSameColorBeat (fun z : M.Point => z = M.mark)) :
    ActualAttachment M models := by
  obtain ⟨length,test⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨index,bound,raw⟩ := List.mem_iff_getElem.mp listed
  have available : index < proofs.length := (beq_iff_eq.mp length) ▸ bound
  have pair : ((attachmentGrid l u small large).zip proofs)[index]? = some (selection,proofs[index]) :=
    List.getElem?_zip_eq_some.mpr ⟨by simpa [List.getElem?_eq_getElem bound] using congrArg some raw,
      List.getElem?_eq_getElem available⟩
  have checked := List.all_eq_true.mp test _ (List.mem_of_getElem? pair)
  apply AttachmentDisposition.sound order p iso pin clean (witness := proofs[index])
  simpa only [AttachmentDisposition.check,attachmentEdge_eq] using checked

#print axioms relabelCheck_sound
#print axioms gridCheck_sound

end FiniteTopology.MarkedOrder.ThirteenOneSide
