module

public import FiniteTopologyModernTwoMiddleDeepLink
public import FiniteTopologyModernTwelveSevenCoreLevels
public import FiniteTopologyModernSevenPairCover

@[expose] public section

namespace FiniteTopology.MarkedOrder

open Topology ObstructionStructure
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false

structure TwelveSevenMinimalFrame (P : Type) [PartialOrder P] (x : P) where
  link : TwoMiddleUpperLink x
  base : Fin 2 → P
  base_inj : Function.Injective base
  base_ne_mark : ∀ i, base i ≠ x
  base_min : ∀ i, IsMin (base i)
  minimal_cases : ∀ z, IsMin z → z = x ∨ ∃ i, z = base i
  left_base : ∃! i, base i < link.left
  right_base : ∃! i, base i < link.right
  hub_max : IsMax link.common
  exterior_above_bases : ∀ z, IsMax z → z ≠ link.common → ∀ i, base i < z

private theorem either_fin_two {i j : Fin 2} (different : i ≠ j) (k : Fin 2) : k = i ∨ k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

theorem ordinary_seven_beatFree_source_shape (M : MarkedOrder.{0})
    [Fintype M.Point] [DecidableEq M.Point] (small : Nat.card M.Point ≤ 12) {b j : Nat}
    (profile : HasAtlasProfile M 7 2 b j) (noBeat : NoBeat M.Point) :
    Nat.card M.Point = 12 ∧ (minima M.Point).card = 3 ∧
      (middle M.Point).card = 2 ∧ (maxima M.Point).card = 7 ∧
      (IsMin M.mark ∨ IsMax M.mark) := by
  obtain ⟨_, _, connected, endpoints⟩ := profile
  obtain ⟨weak, before, _⟩ := endpoints.holds
  obtain ⟨three, seven, levels⟩ := deep_seven_ordinary_core_levels noBeat connected before
  have cardM : Fintype.card M.Point ≤ 12 := (Nat.card_eq_fintype_card (α := M.Point)) ▸ small
  have atMost : (middle M.Point).card ≤ 2 := by omega
  have atLeast : 2 ≤ (middle M.Point).card := by
    by_contra! few
    have unique (a b : M.Point) (am : IsMiddle a) (bm : IsMiddle b) : a = b :=
      Finset.card_le_one.mp (by omega : (middle M.Point).card ≤ 1)
        a (mem_middle.mpr am) b (mem_middle.mpr bm)
    exact (weak_is_beat_of_unique_middle unique M.mark weak).elim
      (noBeat M.mark).1 (noBeat M.mark).2
  refine ⟨?_, by omega, by omega, by omega, noBeat_weak_extremal_of_middle_le_two noBeat atMost weak⟩
  rw [Nat.card_eq_fintype_card]
  omega

/-- If ordinary seven persists, a beat-free source can only have a minimal
mark. With a maximal mark the survivor has at most six maxima. -/
theorem minimal_of_ordinary_seven_same_beat_free (M : MarkedOrder.{0})
    [Fintype M.Point] [DecidableEq M.Point] (small : Nat.card M.Point ≤ 12) {j : Nat}
    (profile : HasAtlasProfile M 7 2 7 j) (noBeat : NoBeat M.Point) : IsMin M.mark := by
  classical
  obtain ⟨_,_,_,seven,forms⟩ := ordinary_seven_beatFree_source_shape M small profile noBeat
  refine forms.resolve_right (fun maximal => ?_)
  obtain ⟨_,_,_,profiles⟩ := profile
  obtain ⟨_,_,after⟩ := profiles.holds
  let Q := {p : M.Point // p ≠ M.mark}
  letI : Fintype Q := Fintype.ofFinite _
  have wasMax (p : Q) (peak : IsMax p) : IsMax p.val := by
    by_contra nonmax
    obtain ⟨a,b,different,_,_,pa,pb⟩ := exists_two_maxima_above noBeat nonmax
    by_cases marked : a = M.mark
    · have other : b ≠ M.mark := fun equal => different (marked.trans equal.symm)
      exact peak.not_lt (show p < (⟨b,other⟩ : Q) from pb)
    · exact peak.not_lt (show p < (⟨a,marked⟩ : Q) from pa)
  let oldPeaks := (maxima M.Point).erase M.mark
  have six : oldPeaks.card = 6 := by
    change ((maxima M.Point).erase M.mark).card = 6
    rw [Finset.card_erase_of_mem (mem_maxima.mpr maximal),seven]
  let embed (v : (maxima Q : Type)) : oldPeaks :=
    ⟨v.val.val,Finset.mem_erase.mpr ⟨v.val.property,mem_maxima.mpr (wasMax v.val (mem_maxima.mp v.property))⟩⟩
  have injective : Function.Injective embed := fun a b equal =>
    Subtype.ext (Subtype.ext (congrArg (fun x : oldPeaks => x.val) equal))
  have bound := Fintype.card_le_of_injective embed injective
  rw [Fintype.card_coe,Fintype.card_coe,six] at bound
  exact after.1.2 _ (by omega) (hasCategoricalOpenCover_maxima Q)

private theorem contractible_peak_pair
    {P : Type} [PartialOrder P] [Fintype P] {x : P}
    (frame : TwelveSevenMinimalFrame P x) (noBeat : NoBeat P)
    (missingIndex : Fin 2) (missing : ¬ frame.base missingIndex ≤ frame.link.common) :
    ∃ tip : P, IsMax tip ∧ tip ≠ frame.link.common ∧
      ContractibleSpace (WithLowerSet {p : P // p ≤ frame.link.common ∨ p ≤ tip}) := by
  classical
  let hub := frame.link.common
  let arm := frame.link.left
  let base := frame.base missingIndex
  obtain ⟨tip,tipMax,armBelow,notHub⟩ : ∃ tip : P, IsMax tip ∧ arm < tip ∧ tip ≠ hub := by
    obtain ⟨p,q,unequal,peakP,peakQ,ap,aq⟩ :=
      exists_two_maxima_above noBeat frame.link.left_middle.2
    by_cases eq : p = hub
    · exact ⟨q,peakQ,aq,fun same => unequal (eq.trans same.symm)⟩
    · exact ⟨p,peakP,ap,eq⟩
  have lowBase : base < tip := frame.exterior_above_bases tip tipMax notHub missingIndex
  obtain ⟨retained,retainedBelow,_⟩ := frame.left_base
  have different : retained ≠ missingIndex := by
    intro same
    exact missing ((same ▸ retainedBelow.le).trans frame.link.left_lt_common.le)
  have armGreatest (p : P) (belowTip : p < tip) (notBase : p ≠ base) : p ≤ arm := by
    by_cases low : IsMin p
    · rcases frame.minimal_cases p low with eq | ⟨q,equal⟩
      · exact eq.symm ▸ frame.link.x_lt_left.le
      · rcases either_fin_two different q with rfl | rfl
        · exact equal.symm ▸ retainedBelow.le
        · exact False.elim (notBase equal)
    · rcases frame.link.middle_cases p ⟨low,fun top => top.not_lt belowTip⟩ with eq | eq
      · exact eq.le
      · exact False.elim (notHub (frame.link.common_unique tip armBelow (eq ▸ belowTip)))
  let W := {p : P // p ≤ hub ∨ p ≤ tip}
  let baseW : W := ⟨base,Or.inr lowBase.le⟩
  let tipW : W := ⟨tip,Or.inr le_rfl⟩
  let armW : W := ⟨arm,Or.inr armBelow.le⟩
  let hubW : W := ⟨hub,Or.inl le_rfl⟩
  have up : UpBeat baseW := by
    refine ⟨tipW,lowBase,?_⟩
    intro z above
    change base < z.val at above
    rcases z.property with underHub | underTip
    · exact False.elim (missing (above.le.trans underHub))
    · rcases lt_or_eq_of_le underTip with strict | same
      · exact False.elim (missing (above.le.trans
          ((armGreatest z.val strict above.ne.symm).trans frame.link.left_lt_common.le)))
      · exact same.ge
  let V := {p : W // p ≠ baseW}
  let tipV : V := ⟨tipW,fun eq => lowBase.ne (congrArg Subtype.val eq).symm⟩
  let armV : V := ⟨armW,fun eq => by
    have same : arm = base := congrArg Subtype.val eq
    apply missing
    change base ≤ hub
    rw [← same]
    exact frame.link.left_lt_common.le⟩
  let hubV : V := ⟨hubW,fun eq => missing (congrArg Subtype.val eq).ge⟩
  have down : DownBeat tipV := by
    refine ⟨armV,armBelow,?_⟩
    intro z strict
    exact armGreatest z.val.val strict (fun eq => z.property (Subtype.ext eq))
  let T := {p : V // p ≠ tipV}
  let peak : T := ⟨hubV,fun eq => notHub (congrArg (fun z : V => z.val.val) eq).symm⟩
  have greatest : ∀ p : T, p ≤ peak := by
    intro p
    rcases p.val.val.property with below | below
    · exact below
    · have notTip : p.val.val.val ≠ tip :=
        fun eq => p.property (Subtype.ext (Subtype.ext eq))
      have notBase : p.val.val.val ≠ base := fun eq => p.val.property (Subtype.ext eq)
      exact (armGreatest _ (lt_of_le_of_ne below notTip) notBase).trans frame.link.left_lt_common.le
  have trivial : ContractibleSpace (WithLowerSet T) := by
    apply (contractible_iff_id_nullhomotopic _).mpr
    exact ⟨WithLowerSet.toLowerSet peak,lowerSet_homotopic_of_pointwise_le
      (OrderHom.id : T →o T) (OrderHom.const T peak) greatest⟩
  obtain ⟨foldTip⟩ := beatDeletion_lowerSubdivision_homotopyEquiv (Or.inr down) 0
  obtain ⟨foldBase⟩ := beatDeletion_lowerSubdivision_homotopyEquiv (Or.inl up) 0
  have deleteTip : ContractibleSpace (WithLowerSet V) := foldTip.contractibleSpace_iff.mpr trivial
  have collapse : ContractibleSpace (WithLowerSet W) := foldBase.contractibleSpace_iff.mpr deleteTip
  exact ⟨tip,tipMax,notHub,collapse⟩

theorem twelve_seven_minimal_frame_same_ordinary (M : MarkedOrder.{0})
    [Fintype M.Point] [DecidableEq M.Point]
    (small : Nat.card M.Point ≤ 12) {b j : Nat}
    (profile : HasAtlasProfile M 7 2 b j)
    (noBeat : NoBeat M.Point) (minimal : IsMin M.mark) :
    Nonempty (TwelveSevenMinimalFrame M.Point M.mark) := by
  classical
  obtain ⟨size,three,two,_,_⟩ := ordinary_seven_beatFree_source_shape M small profile noBeat
  obtain ⟨_,_,connected,profiles⟩ := profile
  obtain ⟨weak,_,_⟩ := profiles.holds
  letI : Nontrivial M.Point := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := nontrivial_connected_no_isolated M.mark
    ((orderComponentCount_eq_one_iff_connected M.mark).mp connected)
  have upper : ContractibleSpace (WithUpperSet {p : M.Point // M.mark < p}) := by
    rcases weak with lower | upper
    · letI := lower
      obtain ⟨some⟩ : Nonempty (WithUpperSet {p : M.Point // p < M.mark}) := inferInstance
      exact False.elim (minimal.not_lt some.ofUpperSet.property)
    · exact upper
  obtain ⟨link⟩ := twoMiddleUpperLink_of_contractible noBeat two.le upper
  obtain ⟨raw⟩ := link.survivorGeometry noBeat minimal three noIsolated
  let base := raw.base
  let listed : Finset M.Point := {base 0,base 1,M.mark}
  have distinct : base 0 ≠ base 1 := raw.base_injective.ne (by decide)
  have card : listed.card = 3 := by simp [listed,distinct,base,raw.base_survives]
  have included : listed ⊆ minima M.Point := by
    intro z member
    simp only [listed,Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact mem_minima.mpr (raw.base_min 0)
    · exact mem_minima.mpr (raw.base_min 1)
    · exact mem_minima.mpr minimal
  have allMinimal : listed = minima M.Point := Finset.eq_of_subset_of_card_le included (by omega)
  have baseCases (z : M.Point) (low : IsMin z) (other : z ≠ M.mark) : ∃ i, z = base i := by
    have hit : z ∈ listed := allMinimal.symm ▸ mem_minima.mpr low
    simp only [listed,Finset.mem_insert,Finset.mem_singleton] at hit
    rcases hit with eq | eq | eq
    · exact ⟨0,eq⟩
    · exact ⟨1,eq⟩
    · exact False.elim (other eq)
  have atMid (v : M.Point) (middle : IsMiddle v) : ∃! i, base i < v := by
    have neq : v ≠ M.mark := fun same => middle.1 (same.symm ▸ minimal)
    obtain ⟨idx,le,only⟩ := raw.lower_unique v neq middle.2
    have ne (k : Fin 2) : base k ≠ v := fun same => middle.1 (same ▸ raw.base_min k)
    exact ⟨idx,lt_of_le_of_ne le (ne idx),fun k high => only k high.le⟩
  have hubMax : IsMax link.common := by
    intro y hy
    rcases lt_or_eq_of_le hy with high | equal
    · exact (link.common_unique y (link.left_lt_common.trans high) (link.right_lt_common.trans high)).le
    · exact equal.ge
  have side (v w y : M.Point) (vm : IsMiddle v) (xv : M.mark < v)
      (mids : ∀ z, IsMiddle z → z = v ∨ z = w) (vy : v < y) (notW : ¬ w < y) (idx : Fin 2) :
      base idx < y := by
    obtain ⟨near,vNear,only⟩ := atMid v vm
    obtain ⟨p,py,notV⟩ : ∃ p : M.Point, p < y ∧ ¬ p ≤ v := by
      by_contra! none
      exact (noBeat y).2 ⟨v,vy,none⟩
    have lowP : IsMin p := by
      by_contra notMin
      rcases mids p ⟨notMin,fun top => top.not_lt py⟩ with eq | eq
      · exact notV eq.le
      · exact notW (eq ▸ py)
    have away : p ≠ M.mark := fun same => notV (same.symm ▸ xv.le)
    obtain ⟨far,same⟩ := baseCases p lowP away
    have distinctIdx : near ≠ far := by
      intro eq
      exact notV (same.symm ▸ (eq ▸ vNear.le))
    rcases either_fin_two distinctIdx idx with rfl | rfl
    · exact vNear.trans vy
    · exact same ▸ py
  have exterior (y : M.Point) (peak : IsMax y) (notHub : y ≠ link.common) (idx : Fin 2) :
      base idx < y := by
    by_cases upper : M.mark < y
    · rcases link.covers y upper with left | right
      · have strict : link.left < y :=
          lt_of_le_of_ne left (fun eq => link.left_middle.2 (eq.symm ▸ peak))
        exact side link.left link.right y link.left_middle link.x_lt_left link.middle_cases strict
          (fun other => notHub (link.common_unique y strict other)) idx
      · have strict : link.right < y :=
          lt_of_le_of_ne right (fun eq => link.right_middle.2 (eq.symm ▸ peak))
        exact side link.right link.left y link.right_middle link.x_lt_right
          (fun z hz => (link.middle_cases z hz).symm) strict
          (fun other => notHub (link.common_unique y other strict)) idx
    · obtain ⟨p,q,different,lowP,lowQ,py,qy⟩ := exists_two_minima_below noBeat (fun below =>
        noIsolated y ⟨below,peak⟩)
      obtain ⟨left,lp⟩ := baseCases p lowP (fun eq => upper (eq ▸ py))
      obtain ⟨right,rq⟩ := baseCases q lowQ (fun eq => upper (eq ▸ qy))
      have notEqual : left ≠ right := fun z => different (lp.trans ((congrArg base z).trans rq.symm))
      rcases either_fin_two notEqual idx with rfl | rfl
      · exact lp ▸ py
      · exact rq ▸ qy
  exact ⟨⟨link,base,raw.base_injective,raw.base_survives,raw.base_min,
    fun z low => by by_cases eq : z = M.mark; exact .inl eq; exact .inr (baseCases z low eq),
    atMid link.left link.left_middle,atMid link.right link.right_middle,hubMax,exterior⟩⟩


theorem same_ordinary_seven_hub_sees_both (M : MarkedOrder.{0})
    [Fintype M.Point] [DecidableEq M.Point]
    (small : Nat.card M.Point ≤ 12) {j : Nat}
    (profile : HasAtlasProfile M 7 2 7 j) (noBeat : NoBeat M.Point)
    (frame : TwelveSevenMinimalFrame M.Point M.mark) :
    ∀ a, frame.base a < frame.link.common := by
  classical
  obtain ⟨size,_,_,seven,_⟩ := ordinary_seven_beatFree_source_shape M small profile noBeat
  obtain ⟨_,_,connected,profiles⟩ := profile
  obtain ⟨_,before,_⟩ := profiles.holds
  letI : Nontrivial M.Point := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := nontrivial_connected_no_isolated M.mark
    ((orderComponentCount_eq_one_iff_connected M.mark).mp connected)
  intro a
  by_contra notAbove
  have missing : ¬ frame.base a ≤ frame.link.common := by
    intro below
    refine notAbove (lt_of_le_of_ne below ?_)
    intro eq
    exact noIsolated frame.link.common ⟨eq ▸ frame.base_min a,frame.hub_max⟩
  obtain ⟨tip,peak,different,contractible⟩ := contractible_peak_pair frame noBeat a missing
  have tooFew :=
    DeepSevenPairCover.hasCategoricalOpenCover_one_fewer_than_maxima_of_pair frame.hub_max peak different.symm contractible
  exact before.1.2 _ (by omega) tooFew

#print axioms ordinary_seven_beatFree_source_shape
#print axioms minimal_of_ordinary_seven_same_beat_free
#print axioms twelve_seven_minimal_frame_same_ordinary
#print axioms same_ordinary_seven_hub_sees_both

end FiniteTopology.MarkedOrder
