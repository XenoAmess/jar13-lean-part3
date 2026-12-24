module

public import FiniteTopologyDeepEightMarkedIrreducible436
public import FiniteTopologyGreedyWeakCheck

@[expose] public section

namespace FiniteTopology.DeepEightScreen

open MarkedOrder Topology ObstructionStructure

set_option linter.style.haveILetI false

/-- Remove beat points in a deterministic order, keeping the surviving labels. -/
def greedyCoreLabels (r : Rows) : Nat → List Nat → List Nat
  | 0, active => active
  | fuel + 1, active =>
    match active.find? (beatWithin r active) with
    | none => active
    | some deleted => greedyCoreLabels r fuel (active.erase deleted)

private def activeEraseOrderIso {n : Nat} {r : Rows} (order : StrictOrder n r) {active : List Nat}
    (unique : active.Nodup) (x : ActiveVertices n active) :
    @OrderIso (ActiveVertices n (active.erase x.val.val)) {y : ActiveVertices n active // y ≠ x}
      (activeOrder order (active.erase x.val.val)).toLE
      (@Subtype.partialOrder (ActiveVertices n active) (activeOrder order active) (fun y => y ≠ x)).toLE := by
  let build (y : ActiveVertices n (active.erase x.val.val)) : {z : ActiveVertices n active // z ≠ x} :=
    ⟨⟨y.val, (unique.mem_erase_iff.mp y.property).2⟩, fun e =>
      (unique.mem_erase_iff.mp y.property).1 (congrArg (fun z : ActiveVertices n active => z.val.val) e)⟩
  let reverse (y : {z : ActiveVertices n active // z ≠ x}) : ActiveVertices n (active.erase x.val.val) :=
    ⟨y.val.val, unique.mem_erase_iff.mpr
      ⟨fun e => y.property (Subtype.ext (Fin.ext e)), y.val.property⟩⟩
  exact ⟨⟨build, reverse, fun _ => Subtype.ext rfl, fun _ => Subtype.ext (Subtype.ext rfl)⟩, Iff.rfl⟩

def profileOnLabels {n : Nat} {r : Rows} (order : StrictOrder n r) (active : List Nat)
    (w s ordinary depth : Nat) : Prop :=
  letI := activeOrder order active
  OrderCategoryDepthAt (ActiveVertices n active) w s ordinary depth

theorem greedyCoreLabels_preserves_profile {n : Nat} {r : Rows} (order : StrictOrder n r)
    (fuel : Nat) {active : List Nat} (unique : active.Nodup) (bounded : ∀ x ∈ active, x < n)
    {w s ordinary depth : Nat}
    (profile : profileOnLabels order active w s ordinary depth) :
    profileOnLabels order (greedyCoreLabels r fuel active) w s ordinary depth := by
  classical
  induction fuel generalizing active with
  | zero => exact profile
  | succ fuel ih =>
    rw [greedyCoreLabels]
    cases chosen : active.find? (beatWithin r active) with
    | none => exact profile
    | some x =>
      let po := activeOrder order active
      let nextOrder := activeOrder order (active.erase x)
      letI : PartialOrder (ActiveVertices n active) := po
      letI : PartialOrder (ActiveVertices n (active.erase x)) := nextOrder
      have present := List.mem_of_find?_eq_some chosen
      let atX : ActiveVertices n active := ⟨⟨x, bounded x present⟩, present⟩
      have beat : UpBeat atX ∨ DownBeat atX :=
        (beatWithin_iff_active order bounded atX).mp (List.find?_some chosen)
      have kept := (orderCategoryDepthAt_iff_of_beatDeletion beat).mp (show
        OrderCategoryDepthAt (ActiveVertices n active) w s ordinary depth from profile)
      exact ih (unique.erase x) (fun x hx => bounded x (List.mem_of_mem_erase hx))
        (kept.of_orderIso (activeEraseOrderIso order unique atX))

/-- Count the maximal vertices of the order restricted to the given labels. -/
def activePeakCount (r : Rows) (active : List Nat) : Nat :=
  (active.filter fun x => !(active.any (strict r x))).length

theorem activePeakCount_eq {n : Nat} {r : Rows} (order : StrictOrder n r)
    {active : List Nat} (unique : active.Nodup) (bounded : ∀ x ∈ active, x < n) :
    letI := activeOrder order active
    activePeakCount r active = (maxima (ActiveVertices n active)).card := by
  classical
  let po := activeOrder order active
  letI : PartialOrder (ActiveVertices n active) := po
  let peaks := active.filter fun x => !(active.any (strict r x))
  have peakUnique : peaks.Nodup := unique.filter _
  have characterize (x : ActiveVertices n active) : x.val.val ∈ peaks ↔
      @IsMax (ActiveVertices n active) (activeOrder order active).toLE x := by
    simp only [peaks, List.mem_filter, x.property, true_and]
    constructor
    · intro noAbove y above
      change x.val = y.val ∨ strict r x.val.val y.val.val = true at above
      rcases above with eq | less
      · exact Or.inl eq.symm
      · have hit : active.any (strict r x.val.val) = true :=
          List.any_eq_true.mpr ⟨y.val.val, y.property, less⟩
        rw [hit] at noAbove
        contradiction
    · intro maximal
      cases hit : active.any (strict r x.val.val)
      · rfl
      · obtain ⟨y, present, less⟩ := List.any_eq_true.mp hit
        let high : ActiveVertices n active := ⟨⟨y, bounded y present⟩, present⟩
        have above : po.le x high := Or.inr less
        have back := maximal above
        change high.val = x.val ∨ strict r y x.val.val = true at back
        rcases back with eq | lt
        · have equal : y = x.val.val := congrArg Fin.val eq
          rw [equal, order.irrefl x.val] at less
          contradiction
        · have impossible := order.trans x.val high.val x.val less lt
          rw [order.irrefl x.val] at impossible
          contradiction
  let equiv : (peaks.toFinset : Type) ≃ (maxima (ActiveVertices n active) : Type) :=
    ⟨fun x => ⟨⟨⟨x.val, bounded x.val (List.mem_filter.mp (List.mem_toFinset.mp x.property)).1⟩,
        (List.mem_filter.mp (List.mem_toFinset.mp x.property)).1⟩,
        mem_maxima.mpr ((characterize _).mp (List.mem_toFinset.mp x.property))⟩,
      fun x => ⟨x.val.val.val, List.mem_toFinset.mpr ((characterize _).mpr (mem_maxima.mp x.property))⟩,
      fun _ => Subtype.ext rfl, fun _ => Subtype.ext (Subtype.ext (Fin.ext rfl))⟩
  have count := Fintype.card_congr equiv
  rw [Fintype.card_coe, Fintype.card_coe, List.toFinset_card_of_nodup peakUnique] at count
  exact count

def survivorLabels {n : Nat} (mark : Fin n) : List Nat := (List.range n).erase mark.val

def survivorOrderIso {n : Nat} {r : Rows} (order : StrictOrder n r) (mark : Fin n) :
    @OrderIso (ActiveVertices n (survivorLabels mark))
      {x : CategoryOrder order // x ≠ (show CategoryOrder order from mark)}
      (activeOrder order (survivorLabels mark)).toLE
      (@Subtype.partialOrder (CategoryOrder order) (inferInstanceAs (PartialOrder (CategoryOrder order)))
        (fun x => x ≠ (show CategoryOrder order from mark))).toLE := by
  have label_spec (i : Fin n) : i.val ∈ survivorLabels mark ↔ i ≠ mark := by
    simp only [survivorLabels, List.nodup_range.mem_erase_iff, List.mem_range, i.isLt, and_true]
    exact not_congr Fin.ext_iff.symm
  refine ⟨Equiv.subtypeEquivRight label_spec, fun {a b} => ?_⟩
  change order.toPartialOrder.le a.val b.val ↔ order.toPartialOrder.le a.val b.val
  rfl

theorem greedyCoreLabels_sublist (r : Rows) (fuel : Nat) {xs : List Nat} :
    (greedyCoreLabels r fuel xs).Sublist xs := by
  induction fuel generalizing xs with
  | zero => exact List.Sublist.refl _
  | succ fuel ih =>
    unfold greedyCoreLabels
    split
    · exact List.Sublist.refl _
    · exact ih.trans List.erase_sublist

theorem survivorReducedProfile {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    (profile : HasAtlasProfile (ofRows order mark) 8 2 8 1) :
    profileOnLabels order (greedyCoreLabels r 12 (survivorLabels mark)) 2 2 8 1 := by
  classical
  let active := survivorLabels mark
  have unique : active.Nodup := List.nodup_range.erase _
  have bounded : ∀ x ∈ active, x < 13 :=
    fun _ h => List.mem_range.mp (List.mem_of_mem_erase h)
  letI : PartialOrder (ActiveVertices 13 active) := activeOrder order active
  let _ : Fintype (ofRows order mark).Point := inferInstanceAs (Fintype (Fin 13))
  obtain ⟨_, _, _, endpoints⟩ := profile
  obtain ⟨_, _, after⟩ := endpoints.holds
  have carried := after.of_orderIso (survivorOrderIso order mark)
  exact greedyCoreLabels_preserves_profile order 12 unique bounded carried

/-- A realization must have at least eight maximal vertices in the
terminal order obtained by greedy ordinary beat reduction of the survivor. -/
theorem survivor_core_has_eight_peaks {r : Rows} (order : StrictOrder 13 r) (mark : Fin 13)
    (profile : HasAtlasProfile (ofRows order mark) 8 2 8 1) :
    8 ≤ activePeakCount r (greedyCoreLabels r 12 (survivorLabels mark)) := by
  classical
  let active := survivorLabels mark
  let terminalLabels := greedyCoreLabels r 12 active
  have unique : active.Nodup := List.nodup_range.erase _
  have bounded : ∀ x ∈ active, x < 13 :=
    fun _ h => List.mem_range.mp (List.mem_of_mem_erase h)
  letI : PartialOrder (ActiveVertices 13 terminalLabels) := activeOrder order terminalLabels
  have terminal : OrderCategoryDepthAt (ActiveVertices 13 terminalLabels) 2 2 8 1 :=
    survivorReducedProfile order mark profile
  have keeps := greedyCoreLabels_sublist r 12 (xs := active)
  have count := activePeakCount_eq order (unique.sublist keeps) (fun x h => bounded x (keeps.subset h))
  have tooFew : 8 ≤ (maxima (ActiveVertices 13 terminalLabels)).card :=
    Nat.le_of_not_gt (fun smaller => terminal.1.2 _ smaller categoricalCover_by_maximal_downsets)
  exact count.symm ▸ tooFew

#print axioms greedyCoreLabels_preserves_profile
#print axioms activePeakCount_eq
#print axioms survivorReducedProfile
#print axioms survivor_core_has_eight_peaks

end FiniteTopology.DeepEightScreen
