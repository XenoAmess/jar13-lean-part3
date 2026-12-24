module

public import FiniteTopologyBeatDescriptorEnumeration
public import FiniteTopologyDeepEightTargetCore

@[expose] public section

namespace FiniteTopology.MarkedOrder.R485Regrowth.Eleven

open Topology DeepEightScreen

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    DecidableEq (CategoryOrder order) := inferInstanceAs (DecidableEq (Fin n))

/-- Relabel the surviving vertices in their original increasing order. -/
def compressedRows (r : Rows) (live : List Nat) : Rows :=
  List.ofFn fun i : Fin live.length =>
    extensionMask (fun j =>
      if valid : j < live.length then strict r (live.get i) (live.get ⟨j, valid⟩) else false)
      live.length

theorem strict_compressedRows (r : Rows) (live : List Nat) (i j : Fin live.length) :
    strict (compressedRows r live) i.val j.val = strict r (live.get i) (live.get j) := by
  simp [strict, compressedRows, List.getElem_ofFn,
    testBit_extensionMask, i.isLt, j.isLt]

theorem compressedOrder {n : Nat} {r : Rows} (ord : StrictOrder n r)
    {live : List Nat} (bounded : ∀ i ∈ live, i < n) :
    StrictOrder live.length (compressedRows r live) := by
  let point (i : Fin live.length) : Fin n := ⟨live.get i, bounded _ (List.get_mem _ _)⟩
  refine ⟨fun i => ?_, fun i j k ij jk => ?_⟩
  · rw [strict_compressedRows]
    exact ord.irrefl (point i)
  · rw [strict_compressedRows] at ij jk ⊢
    exact ord.trans (point i) (point j) (point k) ij jk

noncomputable def compressedIso {n : Nat} {r : Rows} (ord : StrictOrder n r)
    {live : List Nat} (unique : live.Nodup) (bounded : ∀ i ∈ live, i < n) :
    @OrderIso (CategoryOrder (compressedOrder ord bounded)) (ActiveVertices n live)
      (compressedOrder ord bounded).toPartialOrder.toLE (activeOrder ord live).toLE := by
  let vertex (i : Fin live.length) : ActiveVertices n live :=
    ⟨⟨live.get i, bounded _ (List.get_mem _ _)⟩, List.get_mem _ _⟩
  have injective : Function.Injective vertex := by
    intro i j same
    exact (List.nodup_iff_injective_get.mp unique) (congrArg (fun a : ActiveVertices n live => a.val.val) same)
  have surjective : Function.Surjective vertex := by
    intro x
    obtain ⟨i, eq⟩ := List.mem_iff_get.mp x.property
    exact ⟨i, Subtype.ext (Fin.ext eq)⟩
  refine ⟨Equiv.ofBijective vertex ⟨injective, surjective⟩, ?_⟩
  intro i j
  change Fin live.length at i j
  change ((vertex i).val = (vertex j).val ∨ strict r (live.get i) (live.get j) = true) ↔
    (i = j ∨ strict (compressedRows r live) i.val j.val = true)
  have same : (vertex i).val = (vertex j).val ↔ i = j :=
    ⟨fun eq => injective (Subtype.ext eq), fun eq => congrArg (Subtype.val ∘ vertex) eq⟩
  rw [same, strict_compressedRows]

/-- The archived selector deletes the first available beat in the surviving
order, with the original point count as fuel. -/
def survivorCoreLabels {n : Nat} (r : Rows) (mark : Fin n) : List Nat :=
  greedyCoreLabels r n (survivorLabels mark)

theorem survivorCoreRows_profile {n : Nat} {r : Rows} (order : StrictOrder n r)
    (mark : CategoryOrder order) {w s ordinary depth : Nat}
    (profile : OrderCategoryDepthAt {y : CategoryOrder order // y ≠ mark} w s ordinary depth) :
    ∃ core : StrictOrder (survivorCoreLabels r (show Fin n from mark)).length
        (compressedRows r (survivorCoreLabels r (show Fin n from mark))),
      OrderCategoryDepthAt (CategoryOrder core) w s ordinary depth := by
  let active := survivorLabels (show Fin n from mark)
  let live := greedyCoreLabels r n active
  have unique : active.Nodup := List.nodup_range.erase _
  have bounded : ∀ x ∈ active, x < n := fun _ h => List.mem_range.mp (List.mem_of_mem_erase h)
  have sub : live.Sublist active := greedyCoreLabels_sublist r n
  have fit : ∀ x ∈ live, x < n := fun x hx => bounded x (sub.subset hx)
  letI : PartialOrder (ActiveVertices n active) := activeOrder order active
  letI : PartialOrder (ActiveVertices n live) := activeOrder order live
  have carried := profile.of_orderIso (survivorOrderIso order (show Fin n from mark))
  have coreProfile := greedyCoreLabels_preserves_profile order n unique bounded carried
  let relabel := compressedIso order (sub.nodup unique) fit
  exact ⟨compressedOrder order fit, coreProfile.of_orderIso relabel⟩

#print axioms survivorCoreRows_profile

end FiniteTopology.MarkedOrder.R485Regrowth.Eleven
