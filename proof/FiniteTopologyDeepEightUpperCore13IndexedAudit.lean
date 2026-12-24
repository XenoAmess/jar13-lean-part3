module

public import FiniteTopologyDeepEightUpperCoreShapeCoverage
public import FiniteTopologyDeepEightUpperCoreEndpointCoverage

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightScreen

/-- Fixed-width lookup keeps a closed finite check local to the selected block. -/
def upperAuditLookup {α : Type} (width : Nat) (chunks : Array (Unit → Array α))
    (index : Nat) : Option α := do
  let chunk ← chunks[index / width]?
  (chunk ())[index % width]?

def CoreRelabelPick.checkLookup {n : Nat} (pick : CoreRelabelPick n)
    (get : Nat → Option Rows) (source : Rows) (oldMark newMark : Fin n) : Bool :=
  match get pick.index with
  | none => false
  | some target => decide (pick.labels.correct source target oldMark newMark)

theorem CoreRelabelPick.soundLookup {n : Nat} {pick : CoreRelabelPick n}
    {get : Nat → Option Rows} {source : Rows} {oldMark newMark : Fin n}
    (checked : pick.checkLookup get source oldMark newMark = true)
    (order : StrictOrder n source) :
    ∃ (target : Rows), get pick.index = some target ∧ ∃ targetOrder : StrictOrder n target,
      ∃ e : CategoryOrder order ≃o CategoryOrder targetOrder, e oldMark = newMark := by
  unfold CoreRelabelPick.checkLookup at checked
  split at checked
  next => simp at checked
  next target located =>
    obtain ⟨targetOrder, e, pin⟩ := MarkedRelabel.correct_sound (of_decide_eq_true checked) order
    exact ⟨target, located, targetOrder, e, pin⟩

def MarkedCoreShapePlan.checkLookup {n : Nat} (entry : MarkedCoreShapePlan n)
    (get : Nat → Option Rows) (anchor : Fin n) : Bool :=
  (List.finRange n).all fun mark =>
    match entry.picks[mark.val]? with
    | none => false
    | some pick => pick.checkLookup get entry.rows mark anchor

abbrev Upper13EndpointEntry := { e : UpperMarkedEndpoint // e.check13 = true }

def upper13EndpointRows (get : Nat → Option Upper13EndpointEntry) (i : Nat) : Option Rows :=
  (get i).map (fun e => e.val.rows)

theorem MarkedCoreShapePlan.excludesLookup13 {entry : MarkedCoreShapePlan 13}
    {get : Nat → Option Upper13EndpointEntry}
    (checked : entry.checkLookup (upper13EndpointRows get) 12 = true)
    (order : StrictOrder 13 entry.rows) (mark : Fin 13) :
    ¬ HasAtlasProfile (ofRows order mark) 8 2 8 1 := by
  intro profile
  have covered := List.all_eq_true.mp checked mark (List.mem_finRange mark)
  split at covered
  next => simp at covered
  next pick _ =>
    obtain ⟨target, found, targetOrder, labels, pin⟩ := CoreRelabelPick.soundLookup covered order
    unfold upper13EndpointRows at found
    cases h : get pick.index with
    | none => simp [h] at found
    | some endpoint =>
      have same : endpoint.val.rows = target := by simpa [h] using found
      subst target
      let _ : Finite (ofRows targetOrder 12).Point := inferInstanceAs (Finite (Fin 13))
      exact UpperMarkedEndpoint.excludes13 endpoint.property targetOrder
        (HasAtlasProfile.of_orderIso (M := ofRows order mark) (N := ofRows targetOrder 12) labels pin profile)

abbrev Upper13ShapeEntry (get : Nat → Option Upper13EndpointEntry) :=
  { e : MarkedCoreShapePlan 13 // e.checkLookup (upper13EndpointRows get) 12 = true }

def upper13UnmarkedRows {ends : Nat → Option Upper13EndpointEntry}
    (get : Nat → Option (Upper13ShapeEntry ends)) (i : Nat) : Option Rows :=
  (get i).map (fun e => e.val.rows)

def CoreShapePlan.checkLookup {n : Nat} (entry : CoreShapePlan n) (get : Nat → Option Rows)
    (probe : Fin n) : Bool :=
  match entry.choice with
  | .inl rejected => rejected.check n entry.rows
  | .inr pick => pick.checkLookup get entry.rows probe (pick.labels.labels.get probe)

theorem CoreShapePlan.excludesLookup13 {entry : CoreShapePlan 13}
    {ends : Nat → Option Upper13EndpointEntry} {get : Nat → Option (Upper13ShapeEntry ends)}
    (checked : entry.checkLookup (upper13UnmarkedRows get) 0 = true)
    (order : StrictOrder 13 entry.rows) (core : SaturatedRowsCore order) (mark : Fin 13) :
    ¬ HasAtlasProfile (ofRows order mark) 8 2 8 1 := by
  intro profile
  unfold CoreShapePlan.checkLookup at checked
  split at checked
  next denied _ => exact denied.excludes order checked core
  next pick _ =>
    obtain ⟨target, found, targetOrder, labels, _⟩ := CoreRelabelPick.soundLookup checked order
    unfold upper13UnmarkedRows at found
    cases h : get pick.index with
    | none => simp [h] at found
    | some shape =>
      have same : shape.val.rows = target := by simpa [h] using found
      subst target
      let _ : Finite (ofRows targetOrder (labels mark)).Point := inferInstanceAs (Finite (Fin 13))
      exact MarkedCoreShapePlan.excludesLookup13 shape.property targetOrder (labels mark)
        (HasAtlasProfile.of_orderIso (M := ofRows order mark) (N := ofRows targetOrder (labels mark))
          labels rfl profile)

structure Upper13IndexedSliceAudit (key : Type) (slice : key → List Rows)
    {ends : Nat → Option Upper13EndpointEntry} (get : Nat → Option (Upper13ShapeEntry ends)) where
  atKey : key
  entries : List (CoreShapePlan 13)
  exactRows : entries.map CoreShapePlan.rows = slice atKey
  checked : entries.all (fun plan => plan.checkLookup (upper13UnmarkedRows get) 0) = true

theorem Upper13IndexedSliceAudit.excludes {key : Type} {slice : key → List Rows} {keys : List key}
    {ends : Nat → Option Upper13EndpointEntry} {get : Nat → Option (Upper13ShapeEntry ends)}
    (audits : List (Upper13IndexedSliceAudit key slice get))
    (complete : audits.map Upper13IndexedSliceAudit.atKey = keys)
    {r : Rows} (found : ∃ k ∈ keys, r ∈ slice k)
    (order : StrictOrder 13 r) (core : SaturatedRowsCore order) (mark : Fin 13) :
    ¬ HasAtlasProfile (ofRows order mark) 8 2 8 1 := by
  obtain ⟨k, belongs, listed⟩ := found
  rw [← complete] at belongs
  obtain ⟨audit, _, rfl⟩ := List.mem_map.mp belongs
  rw [← audit.exactRows] at listed
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp listed
  exact CoreShapePlan.excludesLookup13 (List.all_eq_true.mp audit.checked entry member) order core mark

#print axioms CoreRelabelPick.soundLookup
#print axioms MarkedCoreShapePlan.excludesLookup13
#print axioms CoreShapePlan.excludesLookup13
#print axioms Upper13IndexedSliceAudit.excludes

end FiniteTopology.DeepEightCatalogue
