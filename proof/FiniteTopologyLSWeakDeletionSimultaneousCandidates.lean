module

public import FiniteTopologyLSWeakDeletionSimultaneousRows

@[expose] public section
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

namespace FiniteTopology.WeakDeletionSimultaneous

/-- All single parameters accepted by the two closed-submask loops. -/
def attachmentParameters (n : Nat) (r : Rows) (x : Fin n) : List AttachmentParameters :=
  (((extensionSubmasks (extensionBelow n r x) n).filter (lowerMaskCheck n r)).map
    (fun lo => ⟨false, lo⟩)) ++
  (((extensionSubmasks (extensionAbove n r x) n).filter (upperMaskCheck n r)).map
    (fun hi => ⟨true, hi⟩))

theorem mem_attachmentParameters_iff {n : Nat} {r : Rows} {x : Fin n} {p : AttachmentParameters} :
    p ∈ attachmentParameters n r x ↔ p.Admissible n r x := by
  cases p with
  | mk direction opposite =>
    cases direction <;> simp [attachmentParameters, AttachmentParameters.Admissible]

instance (p q : AttachmentParameters) : Decidable (orderedParameters p q) := by
  unfold orderedParameters
  infer_instance

/-- The three simultaneous loops of the evaluator, as a finite Lean list. -/
def simultaneousParameters (n : Nat) (r : Rows) (x : Fin n) :
    List (AttachmentParameters × AttachmentParameters) :=
  let available := attachmentParameters n r x
  available.flatMap fun p =>
    (available.filter (fun q => decide (orderedParameters p q))).map (fun q => (p,q))

theorem mem_simultaneousParameters_iff {n : Nat} {r : Rows} {x : Fin n}
    {p q : AttachmentParameters} :
    (p,q) ∈ simultaneousParameters n r x ↔
      orderedParameters p q ∧ p.Admissible n r x ∧ q.Admissible n r x := by
  simp only [simultaneousParameters, List.mem_flatMap, List.mem_map, List.mem_filter,
    mem_attachmentParameters_iff, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨first, admissibleFirst, second, ⟨admissibleSecond, accepted⟩, rfl, rfl⟩
    exact ⟨accepted, admissibleFirst, admissibleSecond⟩
  · rintro ⟨accepted, admissibleFirst, admissibleSecond⟩
    exact ⟨p,admissibleFirst,q,⟨admissibleSecond,accepted⟩,rfl,rfl⟩

/-- The chosen order of the two new points may change. The core labels, including
its marked label, are preserved in the isomorphism. -/
def RepresentedBySimultaneous {n : Nat} {r : Rows} {P : Type*} [PartialOrder P]
    (f : Fin n → P) (x : Fin n) (y z : P) : Prop :=
  ∃ p q : AttachmentParameters, (p,q) ∈ simultaneousParameters n r x ∧
    ∃ full : StrictOrder (n+2) (simultaneousRows r x p q), ∃ iso : CategoryOrder full ≃o P,
      (∀ i : Fin n, iso i.castSucc.castSucc = f i) ∧
      ((iso (Fin.last n).castSucc = y ∧ iso (Fin.last (n+1)) = z) ∨
        (iso (Fin.last n).castSucc = z ∧ iso (Fin.last (n+1)) = y))

end FiniteTopology.WeakDeletionSimultaneous

namespace FiniteTopology.DoubleBeatEncoding

open Topology WeakDeletionSimultaneous

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : Fintype (CategoryOrder order) :=
  inferInstanceAs (Fintype (Fin n))

/-- Specialization to an encoded length-two beat-deletion path. Both removed
points must still be beat points with the mark as dominator in the full order. -/
theorem simultaneous_parameters {P : Type*} [PartialOrder P] [DecidableEq P]
    {s t : Finset P} {n : Nat} {r : Rows} {seed : StrictOrder n r}
    {seedLabels : CategoryOrder seed ≃o t} (padding : DoubleBeatEncoding (s := s) seed seedLabels)
    (x : Fin n)
    (beatY : BeatDominatedBy (P := CategoryOrder padding.full) (Fin.last n).castSucc x.castSucc.castSucc)
    (beatZ : BeatDominatedBy (P := CategoryOrder padding.full) (Fin.last (n+1)) x.castSucc.castSucc) :
    RepresentedBySimultaneous (r := r) (P := CategoryOrder padding.full)
      (fun i => i.castSucc.castSucc) x (Fin.last n).castSucc (Fin.last (n+1)) := by
  let f (i : Fin n) : CategoryOrder padding.full := i.castSucc.castSucc
  let y : CategoryOrder padding.full := (Fin.last n).castSucc
  let z : CategoryOrder padding.full := Fin.last (n+1)
  have coreRows (i j : Fin n) : strict r i j = true ↔ f i < f j := by
    change strict r i j = true ↔ strict _ i.castSucc.castSucc j.castSucc.castSucc = true
    rw [appendDownUp_old_old, appendDownUp_old_old]
  have injective : Function.Injective f := (Fin.castSucc_injective (n+1)).comp (Fin.castSucc_injective n)
  have old (i : Fin n) : f i ≠ y ∧ f i ≠ z := by
    constructor
    · intro same
      exact Fin.castSucc_ne_last i ((Fin.castSucc_injective (n+1)) same)
    · exact Fin.castSucc_ne_last i.castSucc
  have different : y ≠ z := Fin.castSucc_ne_last (Fin.last n)
  have complete (v : CategoryOrder padding.full) (vy : v ≠ y) (vz : v ≠ z) : ∃ i : Fin n, f i = v := by
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr vz
    have ne : j ≠ Fin.last n := by
      intro same
      exact vy (hj.symm.trans (congrArg Fin.castSucc same))
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr ne
    exact ⟨i,(congrArg Fin.castSucc hi).trans hj⟩
  obtain ⟨p,q,ordered,vp,vq,full,iso,fixed,labels⟩ :=
    exists_ordered_simultaneousRows f coreRows injective old different complete x beatY beatZ
  exact ⟨p,q,mem_simultaneousParameters_iff.mpr ⟨ordered,vp,vq⟩,full,iso,fixed,labels⟩

#print axioms WeakDeletionSimultaneous.mem_simultaneousParameters_iff
#print axioms simultaneous_parameters

end FiniteTopology.DoubleBeatEncoding
