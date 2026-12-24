module

public import FiniteTopologyDeepEightLastInsertion
public import FiniteTopologyDeepEightMarkedPermutationWitnesses

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder

/-- A finite order relabeling with specified old and new mark labels. -/
structure MarkedRelabel (n : Nat) where
  labels : Vector (Fin n) n

def MarkedRelabel.correct {n : Nat} (w : MarkedRelabel n) (source target : Rows)
    (oldMark newMark : Fin n) : Prop :=
  Function.Injective w.labels.get ∧ w.labels.get oldMark = newMark ∧
    ∀ a b : Fin n, strict source a b = strict target (w.labels.get a) (w.labels.get b)

instance {n : Nat} (w : MarkedRelabel n) (source target : Rows) (oldMark newMark : Fin n) :
    Decidable (w.correct source target oldMark newMark) := by
  unfold MarkedRelabel.correct Function.Injective
  infer_instance

theorem MarkedRelabel.correct_sound {n : Nat} {source target : Rows} {oldMark newMark : Fin n}
    {w : MarkedRelabel n} (h : w.correct source target oldMark newMark) (origin : StrictOrder n source) :
    ∃ next : StrictOrder n target, ∃ label : CategoryOrder origin ≃o CategoryOrder next,
      label oldMark = newMark := by
  obtain ⟨injective, pin, same⟩ := h
  have onto : Function.Surjective w.labels.get := Finite.surjective_of_injective injective
  have next : StrictOrder n target := by
    constructor
    · intro x
      obtain ⟨a, rfl⟩ := onto x
      rw [← same a a]
      exact origin.irrefl a
    · intro x y z xy yz
      obtain ⟨a, rfl⟩ := onto x
      obtain ⟨b, rfl⟩ := onto y
      obtain ⟨c, rfl⟩ := onto z
      rw [← same a b] at xy
      rw [← same b c] at yz
      rw [← same a c]
      exact origin.trans a b c xy yz
  let label : CategoryOrder origin ≃o CategoryOrder next :=
    ⟨Equiv.ofBijective w.labels.get ⟨injective, onto⟩, fun {a b} => by
      let x : Fin n := a
      let y : Fin n := b
      change (w.labels.get x = w.labels.get y ∨
          strict target (w.labels.get x) (w.labels.get y) = true) ↔
        (x = y ∨ strict source x y = true)
      rw [← same x y]
      exact or_congr injective.eq_iff Iff.rfl⟩
  exact ⟨next, label, pin⟩

/-- The pre-insertion order inherits the strict order from an actual extension. -/
theorem preInsertionOrder {n : Nat} {r : Rows} {d : DownUpDescriptor}
    (order : StrictOrder (n + 1) (appendDownUp n r d)) : StrictOrder n r := by
  constructor
  · intro x
    rw [← appendDownUp_old_old r d x x]
    exact order.irrefl x.castSucc
  · intro x y z xy yz
    have xy' : strict (appendDownUp n r d) x.castSucc y.castSucc = true := by
      rwa [appendDownUp_old_old]
    have yz' : strict (appendDownUp n r d) y.castSucc z.castSucc = true := by
      rwa [appendDownUp_old_old]
    rw [← appendDownUp_old_old r d x z]
    exact order.trans _ _ _ xy' yz'

private def addedVertexComplement {n : Nat} {r : Rows} {d : DownUpDescriptor}
    (order : StrictOrder (n + 1) (appendDownUp n r d)) :
    CategoryOrder (preInsertionOrder order) ≃o
      {x : CategoryOrder order // x ≠ (show CategoryOrder order from Fin.last n)} := by
  let forward (i : Fin n) : {x : CategoryOrder order // x ≠ (show CategoryOrder order from Fin.last n)} :=
    ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  let backward (x : {x : CategoryOrder order // x ≠ (show CategoryOrder order from Fin.last n)}) : Fin n :=
    ⟨x.val.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.val.isLt) (fun same => x.property (Fin.ext same))⟩
  refine ⟨⟨forward, backward, fun _ => Fin.ext rfl, fun _ => Subtype.ext (Fin.ext rfl)⟩, ?_⟩
  intro a b
  let x : Fin n := a
  let y : Fin n := b
  change (x.castSucc = y.castSucc ∨ strict (appendDownUp n r d) x.castSucc y.castSucc = true) ↔
    (x = y ∨ strict r x y = true)
  rw [appendDownUp_old_old]
  exact or_congr
    ⟨fun h => Fin.ext (congrArg (fun i : Fin (n + 1) => i.val) h), fun h => congrArg Fin.castSucc h⟩ Iff.rfl

/-- Relabel the twelve-point marked intermediate and reinsert the last
beat vertex. A pinned presentation with the new labels enumerates its
descriptor at the transported mark. -/
theorem relabel_marked_intermediate_reinserts {base normalized : Rows} {last : DownUpDescriptor}
    (origin : StrictOrder 13 (appendDownUp 12 base last)) {w : Fin 12}
    (atW : last ∈ beatInsertionDescriptorsAt 12 base w)
    (next : StrictOrder 12 normalized)
    (map : CategoryOrder (preInsertionOrder origin) ≃o CategoryOrder next)
    (mapMark : map w = (11 : Fin 12)) :
    ∃ d ∈ beatInsertionDescriptorsAt 12 normalized 11,
      ∃ ord : StrictOrder 13 (appendDownUp 12 normalized d),
        ∃ e : CategoryOrder ord ≃o CategoryOrder origin, e (11 : Fin 13) = w.castSucc := by
  let base := map.symm.trans (addedVertexComplement origin)
  have oldMark : (base (11 : Fin 12)).val = (show CategoryOrder origin from w.castSucc) := by
    let i : CategoryOrder next := (11 : Fin 12)
    let old : CategoryOrder (preInsertionOrder origin) := w
    have rew : map.symm i = old :=
      (congrArg (fun u : CategoryOrder next => map.symm u) mapMark).symm.trans (map.symm_apply_apply old)
    change ((addedVertexComplement origin) (map.symm i)).val = _
    rw [rew]
    rfl
  let pinned := encodePinnedDownUp next (show CategoryOrder origin from Fin.last 12) base
  have beat := beatInsertionDescriptorsAt_dominated origin atW
  have transported : BeatDominatedBy (show CategoryOrder origin from Fin.last 12) (base (11 : Fin 12)).val :=
    oldMark.symm ▸ beat
  have emitted := pinned.mem_beatInsertionDescriptorsAt 11 transported
  exact ⟨pinned.descriptor, emitted, pinned.order, pinned.iso, (pinned.old 11).trans oldMark⟩

#print axioms MarkedRelabel.correct_sound
#print axioms relabel_marked_intermediate_reinserts

end FiniteTopology.DeepEightCatalogue
