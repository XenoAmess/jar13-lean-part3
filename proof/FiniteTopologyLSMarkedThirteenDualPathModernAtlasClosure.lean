module

public import FiniteTopologyLSMarkedThirteenDualPathModernAtlasSupport
public import FiniteTopologyLSMarkedThirteenDualPathModernCoverage
public import FiniteTopologyLSMarkedThirteenDualPathModernEvidence

@[expose] public section

/-! Compose actual marked geometry, the exhaustive route, and a verified endpoint model. -/

namespace FiniteTopology.MarkedOrder.ThirteenDualPath

open Topology

private def isoOfStrictLabels {P : Type*} [PartialOrder P] {r : Rows}
    (order : StrictOrder 13 r) (labels : Fin 13 ≃ P)
    (rel : ∀ i j, Arithmetic.entry r i j = true ↔ labels i < labels j) :
    CategoryOrder order ≃o P := ⟨labels, fun {i j} => by
  let i' : Fin 13 := i
  let j' : Fin 13 := j
  change labels i' ≤ labels j' ↔ i' = j' ∨ Arithmetic.entry r i' j' = true
  rw [le_iff_eq_or_lt,labels.apply_eq_iff_eq]
  exact or_congr Iff.rfl (rel i' j').symm⟩

theorem exclude_actual_five_five_of_checked_endpoints
    (aligned : ∀ index route, Arithmetic.routeRecord index = some route →
      ∃ e : VerifiedEvidence, e.candidate.rows = route.target)
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (actual : HasAtlasProfile M a i b j)
    (irreducible : NoSameColorBeat (fun y : M.Point => y = M.mark))
    (lower : ContractibleSpace (WithUpperSet {y : M.Point // y < M.mark}))
    (upper : ContractibleSpace (WithUpperSet {y : M.Point // M.mark < y}))
    (fiveBelow : Nat.card {y : M.Point // y < M.mark} = 5)
    (fiveAbove : Nat.card {y : M.Point // M.mark < y} = 5)
    (twoOutside : Nat.card {y : M.Point // ¬ y ≤ M.mark ∧ ¬ M.mark ≤ y} = 2) :
    False := by
  classical
  obtain ⟨changed,connected,nonBeat,before,after⟩ := actual_endpoints M actual
  obtain ⟨lowerIso⟩ := ThirteenContractibleLinks.lower_link_model
    (Or.inl rfl) fiveBelow (not_or.mp nonBeat).2 irreducible lower
  obtain ⟨upperIso⟩ := ThirteenContractibleLinks.upper_link_model
    (Or.inl rfl) fiveAbove nonBeat irreducible upper
  let Apart := {y : M.Point // ¬ y ≤ M.mark ∧ ¬ M.mark ≤ y}
  let _ : Fintype Apart := Fintype.ofFinite _
  let outsiders := (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans twoOutside)).symm
  let lowerLabels : Fin 5 ≃ {y : M.Point // y < M.mark} := lowerIso.toEquiv
  let upperLabels : Fin 5 ≃ {y : M.Point // M.mark < y} := upperIso.toEquiv
  have lowerPath (k l : Fin 5) : Arithmetic.pathEdge k l = true ↔
      (lowerLabels k).val < (lowerLabels l).val :=
    lowerIso.lt_iff_lt.symm
  have upperPath (k l : Fin 5) : Arithmetic.pathEdge k l = true ↔
      (upperLabels l).val < (upperLabels k).val :=
    upperIso.lt_iff_lt.symm
  obtain ⟨index,route,found,labels,pin,compares⟩ := Arithmetic.route_of_actual_path_links
    size lowerLabels upperLabels outsiders lowerPath upperPath irreducible
  obtain ⟨model,row⟩ := aligned index route found
  let order := orderCheck_sound (FullEvidence.orderCheck model.verified)
  have rel (k l : Fin 13) : Arithmetic.entry model.candidate.rows k l = true ↔ labels k < labels l := by
    simpa only [row] using compares k l
  let iso := isoOfStrictLabels order labels rel
  exact FullEvidence.excludes model.verified order iso pin changed connected before after

#print axioms exclude_actual_five_five_of_checked_endpoints

end FiniteTopology.MarkedOrder.ThirteenDualPath
