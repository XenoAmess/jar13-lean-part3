module

public import FiniteTopologyModernSevenDeepToFiveTwoTightSupport
public import FiniteTopologyModernSevenCertifiedBeatCoverTransfer
public import FiniteTopologyModernCocycleClique
public import FiniteTopologyModernSevenSingleMiddleCaseSupport

@[expose] public section

set_option linter.style.haveILetI false

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo

open Topology TwelveDeepSevenSame

theorem reject_small_source {r : Rows} {m : Fin 12} (ord : StrictOrder 12 r)
    (cover : HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) 6)
    (actual : HasAtlasProfile (ofRows ord m) 7 2 5 2) : False := by
  classical
  obtain ⟨_,fin,_,ends⟩ := actual
  letI : Finite ((ofRows ord m).Point) := fin
  letI : Fintype ((ofRows ord m).Point) := Fintype.ofFinite _
  exact ends.holds.2.1.1.2 6 (by decide) cover

theorem reject_shallow_five_source {r : Rows} {m : Fin 12} (ord : StrictOrder 12 r)
    (cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2)
    (actual : HasAtlasProfile (ofRows ord m) 7 2 5 2) : False := by
  classical
  obtain ⟨_,fin,_,ends⟩ := actual
  letI : Finite ((ofRows ord m).Point) := fin
  letI : Fintype ((ofRows ord m).Point) := Fintype.ofFinite _
  exact firstCoverDenied_of_stable_depth_two ends.holds.2.1 cover

theorem reject_small_five_target {r q : Rows} {m : Fin 12}
    (ord : StrictOrder 12 r) (survivor : StrictOrder 11 q)
    (same : ∀ a b : Fin 11, strict q a b = strict r (m.succAbove a) (m.succAbove b))
    (cover : HasCategoricalOpenCover (WithLowerSet (CategoryOrder survivor)) 4)
    (actual : HasAtlasProfile (ofRows ord m) 7 2 5 2) : False := by
  classical
  let removed := chosenLabelDeleteIso ord survivor m same
  obtain ⟨_,fin,_,ends⟩ := actual
  letI : Finite ((ofRows ord m).Point) := fin
  letI : Fintype ((ofRows ord m).Point) := Fintype.ofFinite _
  letI : Fintype (CategoryOrder survivor) := inferInstanceAs (Fintype (Fin 11))
  letI : DecidableEq (CategoryOrder survivor) := inferInstanceAs (DecidableEq (Fin 11))
  exact (ends.holds.2.2.of_orderIso removed).1.2 4 (by decide) cover

theorem reject_shallow_five_target {r q : Rows} {m : Fin 12}
    (ord : StrictOrder 12 r) (survivor : StrictOrder 11 q)
    (same : ∀ a b : Fin 11, strict q a b = strict r (m.succAbove a) (m.succAbove b))
    (cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder survivor) 1)) 2)
    (actual : HasAtlasProfile (ofRows ord m) 7 2 5 2) : False := by
  classical
  let removed := chosenLabelDeleteIso ord survivor m same
  obtain ⟨_,fin,_,ends⟩ := actual
  letI : Finite ((ofRows ord m).Point) := fin
  letI : Fintype ((ofRows ord m).Point) := Fintype.ofFinite _
  letI : Fintype (CategoryOrder survivor) := inferInstanceAs (Fintype (Fin 11))
  letI : DecidableEq (CategoryOrder survivor) := inferInstanceAs (DecidableEq (Fin 11))
  exact firstCoverDenied_of_stable_depth_two (ends.holds.2.2.of_orderIso removed) cover

structure CocycleRectangle where
  a : Fin 11
  b : Fin 11
  weight : Rows

def CocycleRectangle.check (code : CocycleRectangle) (rows : Rows) (x y : Fin 11) : Bool :=
  (strict rows code.a x && strict rows code.a y && strict rows code.b x && strict rows code.b y) &&
    ((strict code.weight code.a x ^^ strict code.weight code.a y ^^
      strict code.weight code.b x ^^ strict code.weight code.b y)) &&
    (List.finRange 11).all (fun i => !strict code.weight i i) &&
    (List.finRange 11).all (fun i => (List.finRange 11).all (fun j =>
      (!(strict rows i j)) || (List.finRange 11).all (fun k =>
        (!(strict rows j k)) || (strict code.weight i k ==
          (strict code.weight i j ^^ strict code.weight j k)))))

private theorem xor_rectangle {a b c d : Bool} (odd : (a ^^ b ^^ c ^^ d) = true) :
    binaryWeight a - binaryWeight b - binaryWeight c + binaryWeight d ≠ 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> revert odd <;> decide +kernel

theorem no_five_cover_of_checked_rectangles {rows : Rows} (ord : StrictOrder 11 rows)
    (tips : Fin 6 → Fin 11) (checks : Fin 6 → Fin 6 → CocycleRectangle)
    (sound : ∀ i j, i ≠ j → (checks i j).check rows (tips i) (tips j) = true) :
    ¬ HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) 5 := by
  classical
  intro cover
  obtain ⟨U,cat,total⟩ := cover
  let V : Fin 6 → Set (WithLowerSet (CategoryOrder ord)) := Fin.lastCases (U 0) U
  have allCat : ∀ i, IsCategoricalOpen (V i) := by
    intro i
    refine Fin.lastCases (motive := fun k => IsCategoricalOpen (V k)) ?_ (fun j => ?_) i
    · simpa only [V, Fin.lastCases_last] using cat 0
    · simpa only [V, Fin.lastCases_castSucc] using cat j
  have extended : HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) 6 :=
    ⟨V, allCat, fun x => by
      obtain ⟨i,hi⟩ := total x
      exact ⟨i.castSucc,by simpa [V] using hi⟩⟩
  let point (i : Fin 6) : CategoryOrder ord := tips i
  refine (ordinary_of_cocycle_clique point (fun i j diff => ?_) extended).2 5 (by decide)
    ⟨U,cat,total⟩
  let code := checks i j
  have valid := sound i j diff
  change code.check rows (tips i) (tips j) = true at valid
  simp only [CocycleRectangle.check,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,
    forall_true_left,Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨ax,ay⟩,bx⟩,by'⟩,odd⟩,diag⟩,tri⟩ := valid
  have compose (a b c : Fin 11) (ab : strict rows a b = true) (bc : strict rows b c = true) :
      strict code.weight a c = (strict code.weight a b ^^ strict code.weight b c) := by
    rcases tri a b with bad | remaining
    · exact (Bool.false_ne_true (bad.symm.trans ab)).elim
    rcases remaining c with bad | good
    · exact (Bool.false_ne_true (bad.symm.trans bc)).elim
    · exact good
  exact ⟨code.a,code.b,encodedBinaryCocycle ord (fun p q => strict code.weight p q) diag compose,
    Or.inr ax,Or.inr ay,Or.inr bx,Or.inr by',xor_rectangle odd⟩

#print axioms reject_small_source
#print axioms reject_shallow_five_source
#print axioms reject_small_five_target
#print axioms reject_shallow_five_target
#print axioms no_five_cover_of_checked_rectangles

end FiniteTopology.MarkedOrder.TwelveDeepSevenFiveTwo
