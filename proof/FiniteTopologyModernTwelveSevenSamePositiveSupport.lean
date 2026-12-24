module

public import FiniteTopologyModernTwelveSevenSeedSources
public import FiniteTopologyDeepEightOrdinaryLower
public import FiniteTopologyLSCategoricalPieces

public section

set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

open Topology

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

noncomputable def finalLabelDeleteIso {rows target : Rows}
    (source : StrictOrder 12 rows) (survivor : StrictOrder 11 target)
    (same : ∀ i j : Fin 11, strict target i j = strict rows i.castSucc j.castSucc) :
    CategoryOrder survivor ≃o {x : CategoryOrder source // x ≠ Fin.last 11} := by
  let label : CategoryOrder survivor ≃ {x : CategoryOrder source // x ≠ Fin.last 11} :=
    ⟨fun i => ⟨Fin.castSucc i, Fin.castSucc_ne_last i⟩, fun x => Fin.castLT x.val (by
      have different : x.val.val ≠ 11 := fun eq => x.property (Fin.ext eq)
      have bound := x.val.isLt
      omega), fun i => Fin.ext rfl, fun x => Subtype.ext (Fin.ext rfl)⟩
  refine ⟨label, fun {i j} => ?_⟩
  let a : Fin 11 := i
  let b : Fin 11 := j
  change (a.castSucc = b.castSucc ∨ strict rows a.castSucc.val b.castSucc.val = true) ↔
    (a = b ∨ strict target a.val b.val = true)
  rw [Fin.castSucc_inj, same a b]

theorem target_profile_of_cover {rows : Rows} (target : StrictOrder 11 rows)
    (category : HasOrdinaryCategory (WithLowerSet (CategoryOrder target)) 7)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder target) 1)) 2)
    (euler : orderEuler 11 rows ≠ 1) : OrderCategoryDepthAt (CategoryOrder target) 2 2 7 1 := by
  classical
  let Q := CategoryOrder target
  letI : Nonempty Q := ⟨(0 : Fin 11)⟩
  have weakNoncontractible : ¬ ContractibleSpace (OrderRealization Q) := by
    intro h
    have weak := weaklyContractible_of_orderRealization_contractible (P := Q) h
    exact euler (orderEuler_eq_one_of_binary_acyclic target (by decide)
      (binaryAcyclic_of_weakly_contractible target weak.1 weak.2))
  have realized := first.orderRealization_of_iteratedSubdivision
  have weakCategory : HasOrdinaryCategory (OrderRealization Q) 2 := by
    have two := hasCategoricalOpenCover_two_iff.mp realized
    obtain ⟨_, categorical, _⟩ := realized
    obtain ⟨p, _⟩ := (categorical 0).2
    exact HasOrdinaryCategoryTwo.hasOrdinaryCategory
      ⟨⟨p⟩, two, not_categorical_univ_of_not_contractible weakNoncontractible⟩
  have stable := hasStableCategory_two_of_cover Q
    (not_contractible_of_ordinary_category_gt_one (by decide) category) first
  have upper : leastStableSubdivisionDepth stable ≤ 1 :=
    (leastStableSubdivisionDepth_le_iff stable 1).mpr ⟨first, stable.2 1⟩
  have positive : leastStableSubdivisionDepth stable ≠ 0 := by
    intro zero
    have ordinary := (leastStableSubdivisionDepth_eq_zero_iff stable category).mp zero
    omega
  exact ⟨category, weakCategory, stable, by omega⟩

/-- Transport the two certified profiles along the specified survivor order isomorphism. -/
theorem actual_of_ordered_endpoints {P Q : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    [PartialOrder Q] [Fintype Q] [DecidableEq Q]
    (mark : P) {a i b j : Nat} (changes : (a,i) ≠ (b,j))
    (connected : orderComponentCount P = 1) (point : IsWeakPoint mark)
    (before : OrderCategoryDepthAt P 2 2 a i) (after : OrderCategoryDepthAt Q 2 2 b j)
    (labels : Q ≃o {x : P // x ≠ mark}) : HasAtlasProfile ⟨P, inferInstance, mark⟩ a i b j :=
  ⟨changes, inferInstance, connected, inferInstance, inferInstance, point,
    before, after.of_orderIso labels.symm⟩

#print axioms target_profile_of_cover

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
