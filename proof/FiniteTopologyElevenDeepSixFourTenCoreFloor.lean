module

public import FiniteTopologyTwelveDeepSixFourSeedRoster
public import FiniteTopologyElevenDeepSixFourHeightOne
public import FiniteTopologyElevenDeepSixFourNineCoreFloor
import all FiniteTopologyCategoryDepthSupport
import all FiniteTopologySmallLSBipartiteFamily

@[expose] public section

namespace FiniteTopology.MarkedOrder.T11DeepSixFour

open Topology
open TwelveOrdinarySixFour.Seed (seeds InSeedRoster)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def specialSeed : Rows := [1008, 1016, 1016, 768, 0, 0, 0, 0, 0, 0]

theorem special_is_legacy_seed : specialSeed = seeds[1]! := rfl

private def heightOneCheck (rows : Rows) : Bool :=
  (List.finRange 10).all fun k =>
    ((List.finRange 10).all fun i => !strict rows i.val k.val) ||
    ((List.finRange 10).all fun j => !strict rows k.val j.val)

private theorem rows_special_or_heightOne {row : Rows} (listed : row ∈ seeds)
    (order : StrictOrder 10 row) : row = specialSeed ∨ HeightLEOne (CategoryOrder order) := by
  have bank : seeds.all (fun r => r == specialSeed || heightOneCheck r) = true := by
    decide +kernel
  have check := List.all_eq_true.mp bank row listed
  rcases Bool.or_eq_true_iff.mp check with same | clear
  · exact Or.inl (beq_iff_eq.mp same)
  · right
    intro a k b ak kb
    have mid := List.all_eq_true.mp clear k (List.mem_finRange k)
    rcases Bool.or_eq_true_iff.mp mid with noLower | noUpper
    · have tested := List.all_eq_true.mp noLower a (List.mem_finRange a)
      have bit : strict row a.val k.val = true := ak
      simp [bit] at tested
    · have tested := List.all_eq_true.mp noUpper b (List.mem_finRange b)
      have bit : strict row k.val b.val = true := kb
      simp [bit] at tested

private def lowerLabel (omitted : Fin 10) (i : Fin 2) : Fin 10 :=
  if i = 0 then (if omitted = 0 then 1 else 0)
  else (if omitted = 0 ∨ omitted = 1 then 2 else 1)

private def omittedTop (omitted : Fin 10) : Fin 6 :=
  if h : 4 ≤ omitted.val then ⟨omitted.val - 4, by omega⟩ else 5

private def upperLabel (omitted : Fin 10) (j : Fin 5) : Fin 10 :=
  ⟨4 + ((omittedTop omitted).succAbove j).val, by have := ((omittedTop omitted).succAbove j).isLt; omega⟩

private def includeLabel (omitted : Fin 10) : BipartiteTwoOrder 5 → Fin 10 :=
  Sum.elim (lowerLabel omitted) (upperLabel omitted)

private def foldLabel (omitted x : Fin 10) : BipartiteTwoOrder 5 :=
  if x.val < 3 then
    let base : Fin 2 := if x = lowerLabel omitted 0 then 0 else 1
    DiscreteMaxima.base base
  else if x = 3 then
    if 4 ≤ omitted.val ∧ omitted.val < 8 then DiscreteMaxima.base (1 : Fin 2) else DiscreteMaxima.apex 4
  else if x = upperLabel omitted 0 then DiscreteMaxima.apex 0
  else if x = upperLabel omitted 1 then DiscreteMaxima.apex 1
  else if x = upperLabel omitted 2 then DiscreteMaxima.apex 2
  else if x = upperLabel omitted 3 then DiscreteMaxima.apex 3
  else DiscreteMaxima.apex 4

private def bipartiteLeCode : BipartiteTwoOrder 5 → BipartiteTwoOrder 5 → Bool
  | .inl a, .inl b => a.val == b.val
  | .inl _, .inr _ => true
  | .inr _, .inl _ => false
  | .inr a, .inr b => a == b

private theorem bipartiteLeCode_iff (x y : BipartiteTwoOrder 5) : bipartiteLeCode x y = true ↔ x ≤ y := by
  induction x using DiscreteMaxima.cases with
  | hb a =>
    induction y using DiscreteMaxima.cases with
    | hb b =>
      change (a.val == b.val) = true ↔
        DiscreteMaxima.base a ≤ (DiscreteMaxima.base b : BipartiteTwoOrder 5)
      rw [beq_iff_eq, DiscreteMaxima.base_le_base, bipartiteTwoBase_discrete]
      exact ⟨Fin.ext, congrArg Fin.val⟩
    | ha b => exact iff_of_true rfl (DiscreteMaxima.base_le_apex a b)
  | ha a =>
    induction y using DiscreteMaxima.cases with
    | hb b => exact iff_of_false (by change false ≠ true; decide) (DiscreteMaxima.not_apex_le_base a b)
    | ha b =>
      change (a == b) = true ↔ DiscreteMaxima.apex a ≤ (DiscreteMaxima.apex b : BipartiteTwoOrder 5)
      rw [beq_iff_eq, DiscreteMaxima.apex_le_apex]

private theorem fixed_special_order (omitted : Fin 10) :
    (∀ i j : BipartiteTwoOrder 5, bipartiteLeCode i j = true →
      includeLabel omitted i = includeLabel omitted j ∨
        strict specialSeed (includeLabel omitted i).val (includeLabel omitted j).val = true) ∧
    (∀ i j : Fin 10, (i = j ∨ strict specialSeed i.val j.val = true) →
      bipartiteLeCode (foldLabel omitted i) (foldLabel omitted j) = true) ∧
    (∀ i : BipartiteTwoOrder 5, foldLabel omitted (includeLabel omitted i) = i) ∧
    (∀ i : BipartiteTwoOrder 5, includeLabel omitted i ≠ omitted) := by
  fin_cases omitted <;> decide +kernel

theorem special_avoiding_retraction (order : StrictOrder 10 specialSeed) (omitted : CategoryOrder order) :
    ∃ incl : BipartiteTwoOrder 5 →o CategoryOrder order,
      ∃ fold : CategoryOrder order →o BipartiteTwoOrder 5,
        Function.LeftInverse fold incl ∧ ∀ x, incl x ≠ omitted := by
  obtain ⟨forward, backward, left, skips⟩ := fixed_special_order omitted
  let incl : BipartiteTwoOrder 5 →o CategoryOrder order :=
    ⟨includeLabel omitted, fun a b h => forward a b ((bipartiteLeCode_iff a b).mpr h)⟩
  let fold : CategoryOrder order →o BipartiteTwoOrder 5 :=
    ⟨foldLabel omitted, fun a b h => (bipartiteLeCode_iff _ _).mp (backward a b h)⟩
  exact ⟨incl, fold, left, skips⟩

/-- An actual eleven-point deep-six source with an original ten-point core
has ordinary survivor category at least five. -/
theorem ten_point_core_target_floor_of_roster
    (M : MarkedOrder.{0}) [Fintype M.Point] [DecidableEq M.Point] {b j : Nat} (drop : b < 6)
    (actual : HasAtlasProfile M 6 2 b j) (y : M.Point) (beat : UpBeat y ∨ DownBeat y)
    (clean : NoBeat {x : M.Point // x ≠ y}) (listed : InSeedRoster {x : M.Point // x ≠ y}) :
    5 ≤ b := by
  classical
  obtain ⟨_, _, _, endpoints⟩ := actual
  obtain ⟨weak, before, after⟩ := endpoints.holds
  have nonBeat : ¬ (UpBeat M.mark ∨ DownBeat M.mark) := by
    intro marked
    obtain ⟨e⟩ := beatDeletion_lowerSubdivision_homotopyEquiv marked 0
    exact before.1.2 b drop (after.1.1.of_homotopyEquiv e)
  obtain ⟨row, member, order, ⟨label⟩⟩ := listed
  rcases rows_special_or_heightOne member order with same | height
  · subst row
    let whole : (Finset.univ : Finset M.Point) ≃o M.Point :=
      ⟨⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
    let point : (Finset.univ : Finset M.Point) := ⟨y, Finset.mem_univ y⟩
    let remaining := (Finset.univ : Finset M.Point).erase y
    let only : remaining ≃o {x : M.Point // x ≠ y} :=
      ⟨⟨fun x => ⟨x.val, (Finset.mem_erase.mp x.property).1⟩,
        fun x => ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ x.val⟩⟩,
        fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
    have localBeat : UpBeat point ∨ DownBeat point :=
      ((upBeat_iff_orderIso_apply whole point).or (downBeat_iff_orderIso_apply whole point)).mpr beat
    let path : BeatDeletionPath (Finset.univ : Finset M.Point) remaining :=
      .step point localBeat (.done remaining)
    let model := label.trans only.symm
    let fallback : CategoryOrder order := (0 : Fin 10)
    let omitted : CategoryOrder order := if h : M.mark ∈ remaining then model.symm ⟨M.mark, h⟩ else fallback
    obtain ⟨incl, project, left, avoid⟩ := special_avoiding_retraction order omitted
    let insert : BipartiteTwoOrder 5 →o remaining :=
      ⟨fun x => model (incl x), fun _ _ h => model.monotone (incl.monotone h)⟩
    let fold : remaining →o BipartiteTwoOrder 5 :=
      ⟨fun x => project (model.symm x), fun _ _ h => project.monotone (model.symm.monotone h)⟩
    have skips (x : BipartiteTwoOrder 5) : (insert x).val ≠ M.mark := by
      intro equal
      have inside : M.mark ∈ remaining := equal ▸ (insert x).property
      apply avoid x
      have selected : omitted = model.symm ⟨M.mark, inside⟩ := dite_eq_left inside
      rw [selected]
      apply model.injective
      rw [model.apply_symm_apply]
      exact Subtype.ext equal
    refine target_floor_of_core_retraction path M.mark insert fold ?_ skips after.1.1
    intro x
    change project (model.symm (model (incl x))) = x
    rw [model.symm_apply_apply, left x]
  · have complementHeight : HeightLEOne {x : M.Point // x ≠ y} :=
      fun _ _ _ first last => height (label.symm.strictMono first) (label.symm.strictMono last)
    have noWeak (x : {x : M.Point // x ≠ y}) : ¬ IsWeakPoint x := by
      intro witness
      exact (weakPoint_isBeat_of_heightLEOne complementHeight witness).elim (clean x).1 (clean x).2
    exact (nonBeat (weakPoint_isBeat_of_delete_beat_heightLEOne_noWeakPoints
      beat complementHeight noWeak weak)).elim

#print axioms special_is_legacy_seed
#print axioms special_avoiding_retraction
#print axioms ten_point_core_target_floor_of_roster

end FiniteTopology.MarkedOrder.T11DeepSixFour
