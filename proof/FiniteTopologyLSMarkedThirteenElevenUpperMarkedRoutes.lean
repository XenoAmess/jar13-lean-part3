module

public import FiniteTopologyLSMarkedThirteenElevenUpperMaskRoster

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology StrictLinkRoster ThirteenDualOneOutsider

def packedMarkedLabelCheck {n : Nat} (source target : Rows) (sourceMark into : Fin n)
    (labels : List (Fin n)) : Bool :=
  (routeLabels labels sourceMark == into) && packedRelabelCheck source target labels

theorem packedMarkedLabelCheck_sound {n : Nat} {source target : Rows}
    (sourceOrder : StrictOrder n source) {sourceMark into : Fin n}
    {labels : List (Fin n)} (checked : packedMarkedLabelCheck source target sourceMark into labels = true) :
    ∃ targetOrder : StrictOrder n target, MarkedIsomorphic (ofRows sourceOrder sourceMark) (ofRows targetOrder into) := by
  obtain ⟨pinned,packed⟩ := Bool.and_eq_true_iff.mp checked
  have unpacked := packedRelabelCheck_implies_isoFromLabelsCheck packed
  have relation i j := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp unpacked i (List.mem_finRange i)) j (List.mem_finRange j))
  have injection : Function.Injective (routeLabels labels) := by
    intro x y eq
    have matching := beq_iff_eq.mp (relation x y).1
    exact beq_iff_eq.mp (by simpa [eq] using matching.symm)
  let mapping : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (routeLabels labels) ⟨injection,Finite.injective_iff_surjective.mp injection⟩
  have stricts (x y : Fin n) : strict source x y = strict target (mapping x) (mapping y) :=
    beq_iff_eq.mp (relation x y).2
  let targetOrder := strictOrder_of_isomorphic_rows sourceOrder ⟨mapping,stricts⟩
  let iso : CategoryOrder sourceOrder ≃o CategoryOrder targetOrder :=
    ⟨mapping,fun {x y} => by
      let a : Fin n := x
      let b : Fin n := y
      change (mapping a = mapping b ∨ strict target (mapping a) (mapping b) = true) ↔
        (a = b ∨ strict source a b = true)
      rw [mapping.injective.eq_iff,stricts]⟩
  have fixed : routeLabels labels sourceMark = into := beq_iff_eq.mp pinned
  exact ⟨targetOrder,iso,fixed⟩

structure ElevenUpperMarkedRoute where
  mask : Nat
  representative : Nat
  labels : List (Fin 13)

def checkElevenUpperMarkedLabels (r : Rows) (target : ExtensionBucketRoster)
    (routes : List ElevenUpperMarkedRoute) : Bool :=
  routes.all fun entry =>
    match target.get? entry.representative with
    | none => false
    | some model =>
      packedMarkedLabelCheck (rows 0 11 [] r 0 entry.mask) model
        (ThirteenDualOneOutsider.mark 0 11) (0 : Fin 13) entry.labels

def checkElevenUpperMarkedMaskCoverage (masks : List Nat)
    (routes : List ElevenUpperMarkedRoute) : Bool :=
  let chosen := (routes.map (fun route => route.mask))
  masks.all fun m => chosen.contains m

theorem marked_model_of_eleven_upper_mask_route {r : Rows} {up : Nat}
    {target : ExtensionBucketRoster} {routes : List ElevenUpperMarkedRoute} {masks : List Nat}
    (encoded : StrictOrder 13 (rows 0 11 [] r 0 up))
    (known : up ∈ masks)
    (covered : checkElevenUpperMarkedMaskCoverage masks routes = true)
    (checked : checkElevenUpperMarkedLabels r target routes = true) :
    ∃ index model, target.get? index = some model ∧
      ∃ targetOrder : StrictOrder 13 model,
        MarkedIsomorphic (ofRows encoded (ThirteenDualOneOutsider.mark 0 11))
          (ofRows targetOrder (0 : Fin 13)) := by
  have observed := List.all_eq_true.mp covered up known
  rw [List.contains_iff_mem] at observed
  obtain ⟨route,existsRoute,mask⟩ := List.mem_map.mp observed
  have labels := List.all_eq_true.mp checked route existsRoute
  cases model : target.get? route.representative with
  | none => simp [model] at labels
  | some modelData =>
    simp only [model] at labels
    rw [mask] at labels
    exact ⟨route.representative,modelData,model,packedMarkedLabelCheck_sound encoded labels⟩

#print axioms packedMarkedLabelCheck_sound
#print axioms marked_model_of_eleven_upper_mask_route

end FiniteTopology.MarkedOrder.ThirteenOneSide
