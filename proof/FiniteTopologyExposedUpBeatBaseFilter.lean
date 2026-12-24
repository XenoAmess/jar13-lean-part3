module

public import FiniteTopologyExposedUpBeatClassification
public import FiniteTopologyR865EligibleCensus08Complete

@[expose] public section

namespace FiniteTopology.ExposedUpBeats

open MaximalCensusReferee ObstructionStructure
universe u
variable {P : Type u} [PartialOrder P]

inductive Omit where
  | keep
  | noEdge
  | last (x : Fin 8)
  | down (x y : Fin 8)
  | pair (x y z w : Fin 8)

def below8 (s : Rows) (i j : Fin 8) := decide (i = j) || strict s i j

def up8 (s : Rows) (i j : Fin 8) :=
  strict s i j && (List.finRange 8).all fun k => !strict s i k || below8 s j k

def omit8 (s : Rows) : Omit → Bool
  | .keep => false
  | .noEdge => (List.finRange 8).all fun i => (List.finRange 8).all fun j => !strict s i j
  | .last x => (List.finRange 8).all fun y => below8 s y x
  | .down x y => strict s y x &&
      (List.finRange 8).all fun z => !strict s z x || below8 s z y
  | .pair x y z w => strict s x z && up8 s x y && up8 s z w

def retain8 : List Rows → List Omit → List Rows
  | [], _ => []
  | a::rest, [] => a::rest
  | a::rest, t::ts =>
      if omit8 a t then retain8 rest ts else a :: retain8 rest ts

theorem survives {s : Rows} (safe : ∀ t, omit8 s t ≠ true)
    {raw : List Rows} (mem : s ∈ raw) (tests : List Omit) : s ∈ retain8 raw tests := by
  induction raw generalizing tests with
  | nil => simp at mem
  | cons a raw ih =>
    cases tests with
    | nil => exact mem
    | cons t ts =>
      rw [retain8]
      rcases List.mem_cons.mp mem with eq | inside
      · subst a
        rw [ite_eq_right (safe t)]
        exact List.mem_cons_self
      · split
        · exact ih inside ts
        · exact List.mem_cons_of_mem _ (ih inside ts)

theorem omit_safe {s : Rows} (e : Fin 8 → P) (onto : Function.Surjective e)
    (lt : ∀ i j : Fin 8, strict s i j = true ↔ e i < e j)
    (real : Realized P 3) [Fintype P] (edge : ∃ a b : P, a < b) :
    ∀ t, omit8 s t ≠ true := by
  obtain ⟨down, noTop, anti⟩ := three_iff.mp real
  have le (i j) (pass : below8 s i j = true) : e i ≤ e j := by
    rcases Bool.or_eq_true_iff.mp pass with same | small
    · exact (congrArg e (of_decide_eq_true same)).le
    · exact ((lt i j).mp small).le
  have up (i j) (pass : up8 s i j = true) : UpBeat (e i) := by
    obtain ⟨ij, allOK⟩ := Bool.and_eq_true_iff.mp pass
    refine ⟨e j, (lt i j).mp ij, ?_⟩
    intro z iz
    obtain ⟨k, rfl⟩ := onto z
    have ok := List.all_eq_true.mp allOK k (List.mem_finRange _)
    exact le j k (by simpa only [(lt i k).mpr iz, Bool.not_true, Bool.false_or] using ok)
  rintro (_ | _ | x | ⟨x, y⟩ | ⟨x, y, z, w⟩) checked
  · cases checked
  · obtain ⟨a, b, ab⟩ := edge
    obtain ⟨i, rfl⟩ := onto a
    obtain ⟨j, rfl⟩ := onto b
    have hit := List.all_eq_true.mp (List.all_eq_true.mp checked i (List.mem_finRange _))
      j (List.mem_finRange _)
    simp only [(lt i j).mpr ab, Bool.not_true, Bool.false_eq_true] at hit
  · apply noTop (e x)
    intro b
    obtain ⟨i, rfl⟩ := onto b
    exact le i x (List.all_eq_true.mp checked i (List.mem_finRange _))
  · obtain ⟨yx, allOK⟩ := Bool.and_eq_true_iff.mp checked
    apply down (e x)
    refine ⟨e y, (lt y x).mp yx, ?_⟩
    intro z zx
    obtain ⟨k, rfl⟩ := onto z
    have ok := List.all_eq_true.mp allOK k (List.mem_finRange _)
    exact le k y (by simpa only [(lt k x).mpr zx, Bool.not_true, Bool.false_or] using ok)
  · obtain ⟨both, zw⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨xz, xy⟩ := Bool.and_eq_true_iff.mp both
    exact anti _ _ (up x y xy) (up z w zw) ((lt x z).mp xz)

/-- Every tall eleven-point beat-free order with three maxima has its
actual eight-point base on the screened roster. -/
theorem covers_screened [Fintype P] (size : Fintype.card P = 11)
    (top : (maxima P).card = 3) (clean : NoBeat P) (tall : ¬ HeightLEOne P)
    (tests : List Omit) :
    ∃ s ∈ retain8 rowsNoDown08.toList tests, ∃ order : StrictOrder 8 s,
      Nonempty (CategoryOrder order ≃o Base P) := by
  classical
  let _ : Fintype (Base P) := Fintype.ofFinite _
  let _ : Fintype {x : P // IsMax x} := Fintype.ofFinite _
  let eq : {x : P // IsMax x} ≃ (maxima P : Finset P) :=
    Equiv.subtypeEquivRight (fun _ => mem_maxima.symm)
  have nt : Fintype.card {x : P // IsMax x} = 3 :=
    (Fintype.card_congr eq).trans ((Fintype.card_coe _).trans top)
  let split : Base P ⊕ {x : P // IsMax x} ≃ P :=
    (Equiv.sumComm _ _).trans (Equiv.sumCompl IsMax)
  have total := Fintype.card_congr split
  rw [Fintype.card_sum, size, nt] at total
  have card : Fintype.card (Base P) = 8 := by omega
  obtain ⟨s, mem, order, ⟨labels⟩⟩ := coversNoDown08 (Base P) card (necessary clean).down
  have edge : ∃ a b : Base P, a < b := by
    by_contra! shallow
    apply tall
    intro a b c ab bc
    exact shallow ⟨a, fun h => h.not_lt ab⟩ ⟨b, fun h => h.not_lt bc⟩ ab
  have real : Realized (Base P) 3 := ⟨P, inferInstance, inferInstance, clean, top, ⟨OrderIso.refl _⟩⟩
  have safe := omit_safe (s := s) (fun i => labels i) labels.surjective
    (fun i j => labels.lt_iff_lt.symm) real edge
  exact ⟨s, survives safe (Array.mem_def.mp mem) tests, order, ⟨labels⟩⟩

#print axioms survives
#print axioms omit_safe
#print axioms covers_screened

end FiniteTopology.ExposedUpBeats
