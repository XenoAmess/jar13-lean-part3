module

public import FiniteTopologyModernSharpDropProof
public import FiniteTopologyModernSevenSameBeatFreeFrame
import all FiniteTopologyModernSevenPairCover
import all FiniteTopologyLSDiscreteMaxima

@[expose] public section

set_option linter.style.haveILetI false

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u

theorem cover_add_maximum_modern {P : Type*} [PartialOrder P] {a : P} (ha : IsMax a) {k : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet {x : P // x ≠ a}) k) :
    HasCategoricalOpenCover (WithLowerSet P) (k + 1) := by
  let A : Set P := {x | x ≠ a}
  have lower : IsLowerSet A := by
    intro y x hxy hy hx
    exact hy ((ha.eq_of_le (hx ▸ hxy)).symm)
  obtain ⟨U, cat, all⟩ := cover
  let f := DeepSevenPairCover.lowerSubtypeMap A
  let V : Fin (k + 1) → Set (WithLowerSet P) :=
    Fin.lastCases (Iic (WithLowerSet.toLowerSet a)) (fun i => f '' U i)
  refine ⟨V, fun i => ?_, fun x => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [V] using DiscreteMaxima.principal_lower_categorical (WithLowerSet.toLowerSet a)
    · simpa [V] using categoricalOpen_image (DeepSevenPairCover.lowerSubtypeMap_openEmbedding A lower) (cat j)
  · by_cases h : WithLowerSet.ofLowerSet x = a
    · exact ⟨Fin.last k, by simp [V, show x = WithLowerSet.toLowerSet a from h]⟩
    · let y : WithLowerSet A := WithLowerSet.toLowerSet ⟨WithLowerSet.ofLowerSet x, h⟩
      obtain ⟨i, hi⟩ := all y
      have hit : x ∈ f '' U i := ⟨y,hi,rfl⟩
      exact ⟨i.castSucc, by simpa [V] using hit⟩

private theorem allFinTwo {i j : Fin 2} (ij : i ≠ j) (k : Fin 2) : k = i ∨ k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

theorem TwoMiddleSurvivorGeometry.maxima_sub_one_le {P : Type u} [PartialOrder P] [Fintype P]
    {x : P} (g : TwoMiddleSurvivorGeometry x)
    (xMin : IsMin x) (atLeast : 2 ≤ (maxima P).card)
    (noIso : ∀ y : P, ¬ (IsMin y ∧ IsMax y)) {b : Nat}
    (cover : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) :
    (maxima P).card - 1 ≤ b := by
  classical
  let S := (maxima P).erase g.hub
  have sCard : S.card = (maxima P).card - 1 :=
    Finset.card_erase_of_mem (mem_maxima.mpr g.hub_max)
  let index := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let first : Fin S.card := ⟨0,by omega⟩
  let Q := {y : P // y ≠ x}
  let lows (i : Fin 2) : Q := ⟨g.base i,g.base_survives i⟩
  let tips (j : S) : Q := ⟨j.val,fun eq =>
    noIso j.val ⟨eq.symm ▸ xMin,mem_maxima.mp (Finset.mem_erase.mp j.property).2⟩⟩
  let a : Fin 2 := Classical.choose g.hub_supported
  have aBelow : g.base a ≤ g.hub := Classical.choose_spec g.hub_supported
  have hub_unique (missing : ¬ ∀ i, g.base i ≤ g.hub) (j : Fin 2)
      (below : g.base j ≤ g.hub) : j = a := by
    by_contra different
    exact missing (fun i => (allFinTwo different i).elim
      (fun eq => eq.symm ▸ below) (fun eq => eq.symm ▸ aBelow))
  let lower (y : Q) (notmax : ¬ IsMax y.val) : Fin 2 :=
    Classical.choose (g.lower_unique y.val y.property notmax)
  have lowerOK (y : Q) (h : ¬ IsMax y.val) :
      g.base (lower y h) ≤ y.val ∧ ∀ i, g.base i ≤ y.val → i = lower y h :=
    Classical.choose_spec (g.lower_unique y.val y.property h)
  let hubCode : BipartiteTwoOrder S.card :=
    if ∀ i, g.base i ≤ g.hub then DiscreteMaxima.apex first else DiscreteMaxima.base a
  let phi (y : Q) : BipartiteTwoOrder S.card :=
    if max : IsMax y.val then
      if same : y.val = g.hub then hubCode
      else DiscreteMaxima.apex (index ⟨y.val,Finset.mem_erase.mpr ⟨same,mem_maxima.mpr max⟩⟩)
    else DiscreteMaxima.base (lower y max)
  have monotone {y z : Q} (le : y ≤ z) : phi y ≤ phi z := by
    rcases lt_or_eq_of_le le with strict | eq
    swap
    · rw [eq]
    have strict' : y.val < z.val := strict
    have notMaxY : ¬ IsMax y.val := fun m => m.not_lt strict'
    rw [show phi y = DiscreteMaxima.base (lower y notMaxY) from dif_neg notMaxY]
    by_cases maxZ : IsMax z.val
    · rw [show phi z = _ from dif_pos maxZ]
      by_cases hz : z.val = g.hub
      · rw [dif_pos hz]
        by_cases both : ∀ i, g.base i ≤ g.hub
        · rw [show hubCode = DiscreteMaxima.apex first from if_pos both]
          exact trivial
        · rw [show hubCode = DiscreteMaxima.base a from if_neg both]
          have label : lower y notMaxY = a := hub_unique both _ (hz ▸ (lowerOK y notMaxY).1.trans le)
          rw [label]
          exact le_rfl
      · rw [dif_neg hz]
        exact trivial
    · rw [show phi z = DiscreteMaxima.base (lower z maxZ) from dif_neg maxZ]
      have label := (lowerOK z maxZ).2 _ ((lowerOK y notMaxY).1.trans le)
      rw [label]
      exact le_rfl
  let q : Q →o BipartiteTwoOrder S.card := ⟨phi,fun _ _ h => monotone h⟩
  have baseOK (i : Fin 2) : q (lows i) = DiscreteMaxima.base i := by
    have notmax : ¬ IsMax (lows i).val := fun m => noIso _ ⟨g.base_min i,m⟩
    change phi (lows i) = _
    rw [show phi (lows i) = DiscreteMaxima.base (lower (lows i) notmax) from dif_neg notmax]
    rw [← (lowerOK (lows i) notmax).2 i le_rfl]
  have topOK (j : S) : q (tips j) = DiscreteMaxima.apex (index j) := by
    have max : IsMax (tips j).val := mem_maxima.mp (Finset.mem_erase.mp j.property).2
    have diff : (tips j).val ≠ g.hub := (Finset.mem_erase.mp j.property).1
    change phi (tips j) = _
    rw [show phi (tips j) = _ from dif_pos max, dif_neg diff]
  let all : Finset (Fin S.card) := Finset.univ
  have rect := card_le_categoricalOpenCover_of_common_bipartiteTwo_rectangle q lows baseOK
    all (fun j => tips (index.symm j.val))
    (fun j => (topOK (index.symm j.val)).trans (congrArg DiscreteMaxima.apex (index.apply_symm_apply j.val)))
    (fun i j => (g.tips_all _ (mem_maxima.mp (Finset.mem_erase.mp (index.symm j.val).property).2)
      (Finset.mem_erase.mp (index.symm j.val).property).1 i).le) cover
  simpa [all,sCard] using rect

namespace MarkedOrder.TwelveDeepSevenFiveTwo

/-- A beat-free actual ordinary-seven deep source retains ordinary category
at least six under its weak deletion. -/
theorem no_five_of_beat_free_actual_seven (M : MarkedOrder.{0}) [Finite M.Point]
    (size : Nat.card M.Point ≤ 12) {j : Nat}
    (profile : HasAtlasProfile M 7 2 5 j) (core : NoBeat M.Point) : False := by
  classical
  letI : Fintype M.Point := Fintype.ofFinite _
  obtain ⟨card,mins,mids,maxs,extremal⟩ := ordinary_seven_beatFree_source_shape M size profile core
  obtain ⟨_,_,conn,ends⟩ := profile
  obtain ⟨weak,before,after⟩ := ends.holds
  rcases extremal with min | max
  · letI : Nontrivial M.Point := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have noIso := nontrivial_connected_no_isolated M.mark
      ((orderComponentCount_eq_one_iff_connected M.mark).mp conn)
    have upper : ContractibleSpace (WithUpperSet {z : M.Point // M.mark < z}) := by
      rcases weak with lower | upper
      · letI := lower
        obtain ⟨p⟩ : Nonempty (WithUpperSet {z : M.Point // z < M.mark}) := inferInstance
        exact (min.not_lt p.ofUpperSet.property).elim
      · exact upper
    obtain ⟨link⟩ := twoMiddleUpperLink_of_contractible core mids.le upper
    obtain ⟨g⟩ := link.survivorGeometry core min mins noIso
    have impossible := g.maxima_sub_one_le min (by omega) noIso after.1.1
    omega
  · exact before.1.2 6 (by decide) (cover_add_maximum_modern max after.1.1)

#print axioms no_five_of_beat_free_actual_seven

end MarkedOrder.TwelveDeepSevenFiveTwo
end FiniteTopology
