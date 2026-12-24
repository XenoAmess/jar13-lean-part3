module

public import FiniteTopologyDeepEightUpperCoreWitnessed

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightScreen

/-- The index and checked permutation for one finite order relabeling. -/
structure CoreRelabelPick (n : Nat) where
  index : Nat
  labels : MarkedRelabel n

def CoreRelabelPick.check {n : Nat} (pick : CoreRelabelPick n) (roster : Array Rows) (source : Rows)
    (oldMark newMark : Fin n) : Bool :=
  match roster[pick.index]? with
  | none => false
  | some target => decide (pick.labels.correct source target oldMark newMark)

theorem CoreRelabelPick.sound {n : Nat} {pick : CoreRelabelPick n} {roster : Array Rows} {source : Rows}
    {oldMark newMark : Fin n} (checked : pick.check roster source oldMark newMark = true)
    (order : StrictOrder n source) :
    ∃ (target : Rows), roster[pick.index]? = some target ∧ ∃ targetOrder : StrictOrder n target,
      ∃ e : CategoryOrder order ≃o CategoryOrder targetOrder, e oldMark = newMark := by
  unfold CoreRelabelPick.check at checked
  split at checked
  next => simp at checked
  next target listed =>
    obtain ⟨targetOrder, e, pinned⟩ := MarkedRelabel.correct_sound (of_decide_eq_true checked) order
    exact ⟨target, listed, targetOrder, e, pinned⟩

/-- A raw layout is rejected by its source-core conditions or mapped to
the smaller unmarked roster. A single checked permutation transports all marks. -/
structure CoreShapePlan (n : Nat) where
  rows : Rows
  choice : SourceCoreObstruction ⊕ CoreRelabelPick n

def CoreShapePlan.check {n : Nat} (entry : CoreShapePlan n) (roster : Array Rows) (probe : Fin n) : Bool :=
  match entry.choice with
  | .inl rejected => rejected.check n entry.rows
  | .inr pick => pick.check roster entry.rows probe (pick.labels.labels.get probe)

theorem CoreShapePlan.sound {n : Nat} {entry : CoreShapePlan n} {roster : Array Rows} {probe : Fin n}
    (checked : entry.check roster probe = true) (order : StrictOrder n entry.rows)
    (core : SaturatedRowsCore order) :
    ∃ (index : Nat) (target : Rows), roster[index]? = some target ∧ ∃ targetOrder : StrictOrder n target,
      Nonempty (CategoryOrder order ≃o CategoryOrder targetOrder) := by
  unfold CoreShapePlan.check at checked
  split at checked
  next rejected _ => exact (rejected.excludes order checked core).elim
  next pick _ =>
    obtain ⟨target, listed, targetOrder, e, _⟩ := CoreRelabelPick.sound checked order
    exact ⟨pick.index, target, listed, targetOrder, ⟨e⟩⟩

structure MarkedCoreShapePlan (n : Nat) where
  rows : Rows
  picks : List (CoreRelabelPick n)

def MarkedCoreShapePlan.check {n : Nat} (entry : MarkedCoreShapePlan n)
    (roster : Array Rows) (anchor : Fin n) : Bool :=
  (List.finRange n).all fun mark =>
    match entry.picks[mark.val]? with
    | none => false
    | some pick => pick.check roster entry.rows mark anchor

theorem MarkedCoreShapePlan.sound {n : Nat} {entry : MarkedCoreShapePlan n} {roster : Array Rows}
    {anchor : Fin n} (checked : entry.check roster anchor = true)
    (order : StrictOrder n entry.rows) (mark : Fin n) :
    ∃ (index : Nat) (target : Rows), roster[index]? = some target ∧ ∃ targetOrder : StrictOrder n target,
      ∃ e : CategoryOrder order ≃o CategoryOrder targetOrder, e mark = anchor := by
  have found := List.all_eq_true.mp checked mark (List.mem_finRange mark)
  split at found
  next => simp at found
  next pick _ =>
    obtain ⟨target, listed, targetOrder, e, pinned⟩ := CoreRelabelPick.sound found order
    exact ⟨pick.index, target, listed, targetOrder, e, pinned⟩

/-- The checked raw-layout and marked-shape tables have different jobs.
The first transports the order, while the second transports the actual mark. -/
structure UpperCoreShapeAudit (n : Nat) (layouts : List Rows) (anchor : Fin n) where
  rawRoster : Array Rows
  markedRoster : Array Rows
  rawCoverage : ∀ {r}, r ∈ layouts → ∀ (order : StrictOrder n r), SaturatedRowsCore order →
    ∃ (i : Nat) (s : Rows), rawRoster[i]? = some s ∧ ∃ target : StrictOrder n s,
      Nonempty (CategoryOrder order ≃o CategoryOrder target)
  markCoverage : ∀ {i : Nat} {s : Rows}, rawRoster[i]? = some s →
    ∀ (order : StrictOrder n s) (mark : Fin n),
      ∃ (j : Nat) (t : Rows), markedRoster[j]? = some t ∧ ∃ target : StrictOrder n t,
        ∃ e : CategoryOrder order ≃o CategoryOrder target, e mark = anchor

theorem UpperCoreShapeAudit.relabels {n : Nat} {layouts : List Rows} {anchor : Fin n}
    (audit : UpperCoreShapeAudit n layouts anchor) {r : Rows} (listed : r ∈ layouts)
    (order : StrictOrder n r) (core : SaturatedRowsCore order) (mark : Fin n) :
    ∃ (j : Nat) (t : Rows), audit.markedRoster[j]? = some t ∧ ∃ target : StrictOrder n t,
      ∃ e : CategoryOrder order ≃o CategoryOrder target, e mark = anchor := by
  obtain ⟨i, s, located, shape, ⟨labels⟩⟩ := audit.rawCoverage listed order core
  obtain ⟨_, _, final, target, relabel, pin⟩ := audit.markCoverage located shape (labels mark)
  exact ⟨_, _, final, target, labels.trans relabel, pin⟩

theorem UpperCoreShapeAudit.beatFree_excludes
    (audit : UpperCoreShapeAudit 13 (WeakDeletionAddFiveLayout.validLayouts 8) 12)
    (negative : ∀ {j : Nat} {t : Rows}, audit.markedRoster[j]? = some t → ∀ order : StrictOrder 13 t,
      ¬ HasAtlasProfile (ofRows order 12) 8 2 8 1)
    {r : Rows} (listed : r ∈ WeakDeletionAddFiveLayout.validLayouts 8)
    (order : StrictOrder 13 r) (core : SaturatedRowsCore order) (mark : Fin 13) :
    ¬ HasAtlasProfile (ofRows order mark) 8 2 8 1 := by
  intro actual
  obtain ⟨_, _, checked, target, e, mapped⟩ := audit.relabels listed order core mark
  let _ : Finite (ofRows target 12).Point := inferInstanceAs (Finite (Fin 13))
  exact negative checked target
    (HasAtlasProfile.of_orderIso (M := ofRows order mark) (N := ofRows target 12) e mapped actual)

theorem UpperCoreShapeAudit.oneBeat_excludes
    (audit : UpperCoreShapeAudit 12 (WeakDeletionAddFiveCoreLayout.validLayouts 8) 11)
    (negative : ∀ {j : Nat} {t : Rows}, audit.markedRoster[j]? = some t → ∀ {d},
      d ∈ beatInsertionDescriptorsAt 12 t 11 → ∀ order : StrictOrder 13 (appendDownUp 12 t d),
        ¬ HasAtlasProfile (ofRows order 11) 8 2 8 1)
    {r : Rows} (listed : r ∈ WeakDeletionAddFiveCoreLayout.validLayouts 8)
    {w : Fin 12} {d : DownUpDescriptor} (insertion : d ∈ beatInsertionDescriptorsAt 12 r w)
    (order : StrictOrder 13 (appendDownUp 12 r d)) (core : SaturatedRowsCore (preInsertionOrder order)) :
    ¬ HasAtlasProfile (ofRows order w.castSucc) 8 2 8 1 := by
  intro actual
  obtain ⟨_, _, checked, target, e, mapped⟩ := audit.relabels listed (preInsertionOrder order) core w
  obtain ⟨_, final, newOrder, labels, markEq⟩ :=
    relabel_marked_intermediate_reinserts order insertion target e mapped
  let _ : Finite (ofRows newOrder 11).Point := inferInstanceAs (Finite (Fin 13))
  have pin : labels.symm w.castSucc = (11 : Fin 13) :=
    labels.injective ((labels.apply_symm_apply _).trans markEq.symm)
  exact negative checked final newOrder
    (HasAtlasProfile.of_orderIso (M := ofRows order w.castSucc) (N := ofRows newOrder 11)
      labels.symm pin actual)

#print axioms CoreShapePlan.sound
#print axioms MarkedCoreShapePlan.sound
#print axioms UpperCoreShapeAudit.relabels
#print axioms UpperCoreShapeAudit.beatFree_excludes
#print axioms UpperCoreShapeAudit.oneBeat_excludes

end FiniteTopology.DeepEightCatalogue
