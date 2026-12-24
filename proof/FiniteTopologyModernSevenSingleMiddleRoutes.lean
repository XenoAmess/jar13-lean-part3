module

public import FiniteTopologyModernSevenSingleMiddleStarTest
public import FiniteTopologyModernSevenSingleMiddleCaseSupport
public import FiniteTopologyModernSevenSingleMiddleCases00
public import FiniteTopologyModernSevenSingleMiddleCases01
public import FiniteTopologyModernSevenSingleMiddleCases02
public import FiniteTopologyModernSevenSingleMiddleCases03
public import FiniteTopologyModernSevenSingleMiddleCases04
public import FiniteTopologyModernSevenSingleMiddleCases05
public import FiniteTopologyModernSevenSingleMiddleCases06
public import FiniteTopologyModernSevenSingleMiddleCases07
public import FiniteTopologyModernSevenSingleMiddleCases08
public import FiniteTopologyModernSevenSingleMiddleCases09
public import FiniteTopologyModernSevenSingleMiddleCases10
public import FiniteTopologyModernSevenSingleMiddleCases11
public import FiniteTopologyModernSevenSingleMiddleCases12
public import FiniteTopologyModernSevenSingleMiddleCases13
public import FiniteTopologyModernSevenSingleMiddleCases14
public import FiniteTopologyModernSevenSingleMiddleCases15
public import FiniteTopologyModernSevenSingleMiddleCases16
public import FiniteTopologyModernSevenSingleMiddleCases17
public import FiniteTopologyModernSevenSingleMiddleCases18
public import FiniteTopologyModernSevenSingleMiddleCases19
public import FiniteTopologyModernSevenSingleMiddleCases20
public import FiniteTopologyModernSevenSingleMiddleCases21
public import FiniteTopologyModernSevenSingleMiddleCases22

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

def oneMiddleCaseBank : List OneMiddleExclusion :=
  OneMiddleBank.caseGroup00 ++
  OneMiddleBank.caseGroup01 ++
  OneMiddleBank.caseGroup02 ++
  OneMiddleBank.caseGroup03 ++
  OneMiddleBank.caseGroup04 ++
  OneMiddleBank.caseGroup05 ++
  OneMiddleBank.caseGroup06 ++
  OneMiddleBank.caseGroup07 ++
  OneMiddleBank.caseGroup08 ++
  OneMiddleBank.caseGroup09 ++
  OneMiddleBank.caseGroup10 ++
  OneMiddleBank.caseGroup11 ++
  OneMiddleBank.caseGroup12 ++
  OneMiddleBank.caseGroup13 ++
  OneMiddleBank.caseGroup14 ++
  OneMiddleBank.caseGroup15 ++
  OneMiddleBank.caseGroup16 ++
  OneMiddleBank.caseGroup17 ++
  OneMiddleBank.caseGroup18 ++
  OneMiddleBank.caseGroup19 ++
  OneMiddleBank.caseGroup20 ++
  OneMiddleBank.caseGroup21 ++
  OneMiddleBank.caseGroup22

structure OneMiddleRoute where
  input : MiddleInsertion
  model : Nat
  labels : Fin 12 → Fin 12

def OneMiddleRoute.check (parent : Rows) (route : OneMiddleRoute) : Bool :=
  match oneMiddleCaseBank[route.model]? with
  | none => false
  | some sample =>
    (route.labels route.input.mark.castSucc == sample.mark) &&
    decide (Function.Injective route.labels) &&
    (List.finRange 12).all (fun a => (List.finRange 12).all (fun b =>
      strict (appendDownUp 11 parent route.input.d) a b ==
      strict sample.rows (route.labels a) (route.labels b)))

def ScreenedMiddleInputs (parent : Rows) : Prop :=
  ∀ input ∈ oneMiddleInputs parent, ∀ ord : StrictOrder 12 (appendDownUp 11 parent input.d),
    ¬ HasAtlasProfile (ofRows ord input.mark.castSucc) 7 2 7 1

def ScreenedMiddleParent (masks : List Nat) : Prop :=
  oneMiddleParentAdmissible masks = true → ScreenedMiddleInputs (oneMiddleParent masks)

private theorem strict_order_of_checked_relabelling {n : Nat} {r q : Rows}
    (ord : StrictOrder n r) (lab : Fin n → Fin n) (inj : Function.Injective lab)
    (same : ∀ a b : Fin n, strict r a b = strict q (lab a) (lab b)) :
    StrictOrder n q := by
  have onto := Finite.surjective_of_injective inj
  constructor
  · intro i
    obtain ⟨x,rfl⟩ := onto i
    exact (same x x).symm.trans (ord.irrefl x)
  · intro i j k ij jk
    obtain ⟨x,rfl⟩ := onto i
    obtain ⟨y,rfl⟩ := onto j
    obtain ⟨z,rfl⟩ := onto k
    exact (same x z) ▸ ord.trans x y z ((same x y).symm ▸ ij) ((same y z).symm ▸ jk)

theorem checkedMiddleInputs {parent : Rows} {entries : List OneMiddleRoute}
    (full : (oneMiddleInputs parent).all (fun input => (entries.map (fun entry => entry.input.key)).contains input.key) = true)
    (valid : entries.all (fun entry => entry.check parent) = true) :
    ScreenedMiddleInputs parent := by
  intro input mem ord actual
  have found := List.all_eq_true.mp full input mem
  have recorded := List.contains_iff_mem.mp found
  obtain ⟨route,inBank,matched⟩ := List.mem_map.mp recorded
  have same := MiddleInsertion.key_injective matched
  subst input
  have flags := List.all_eq_true.mp valid route inBank
  unfold OneMiddleRoute.check at flags
  cases picked : oneMiddleCaseBank[route.model]? with
  | none =>
      simp [picked] at flags
  | some model =>
      rw [picked] at flags
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
        List.mem_finRange,forall_true_left] at flags
      obtain ⟨⟨fixed, injective⟩, comp⟩ := flags
      let checked := strict_order_of_checked_relabelling ord route.labels injective comp
      let label := checkedLabeling ord checked route.labels injective comp
      letI : Finite ((ofRows checked model.mark).Point) := inferInstanceAs (Finite (Fin 12))
      have transported : HasAtlasProfile (ofRows checked model.mark) 7 2 7 1 :=
        actual.of_orderIso label fixed
      exact model.reject checked transported

theorem middleParentExcludedByShape (masks : List Nat)
    (rejected : oneMiddleParentAdmissible masks = false) : ScreenedMiddleParent masks :=
  fun accept => (Bool.false_ne_true (rejected.symm.trans accept)).elim

#print axioms checkedMiddleInputs

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
