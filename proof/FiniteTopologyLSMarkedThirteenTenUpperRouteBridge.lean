module

public import FiniteTopologyLSMarkedBlockAttachment
public import FiniteTopologyLSMarkedThirteenUpperLinkGeometry
public import FiniteTopologyLSMarkedExtremeTwoOutsiders
public import FiniteTopologyLSMarkedIrreducibleReflection
public import FiniteTopologyLSMarkedStrictLinkMaximalExtension

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology Set Attachment StrictLinkRoster ThirteenDualPath
open ThirteenDualOneOutsider (ideals mem_ideals_iff)

theorem ten_upper_actual_dual_link_and_outsiders
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (geometry : UpperLinkGeometry M 0 10 2) (actual : HasAtlasProfile M a i b j) :
    (∀ x : {x : M.Point // M.mark < x}ᵒᵈ, ¬ DownBeat x) ∧
    (∀ x : {x : M.Point // M.mark < x}ᵒᵈ, ¬ ∀ y : {y : M.Point // M.mark < y}ᵒᵈ, y ≤ x) ∧
    (∀ x : {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x}, IsMin x.val) := by
  obtain ⟨irreducible,empty,_,two,_,_⟩ := geometry
  have minimum : IsMin M.mark := by
    intro p below
    by_contra notAbove
    have edge := lt_of_le_not_ge below notAbove
    have inhabited : Nonempty {x : M.Point // x < M.mark} := ⟨⟨p,edge⟩⟩
    have positive := Nat.card_pos_iff.mpr ⟨inhabited,inferInstance⟩
    omega
  obtain ⟨_,_,nonBeat,_,_⟩ := actual_endpoints M actual
  refine ⟨?_,?_,minimal_mark_two_outsiders_are_minimal M.mark minimum irreducible two⟩
  · intro x
    rintro ⟨y,edge,greatest⟩
    let u := OrderDual.ofDual x
    let v := OrderDual.ofDual y
    have step : u.val < v.val := edge
    apply (noSameColorBeat_mark_iff M.mark).mp irreducible u.val v.val u.property.ne.symm v.property.ne.symm
    refine Or.inl ⟨step,fun z above => ?_⟩
    let later := OrderDual.toDual (⟨z,u.property.trans above⟩ : {p : M.Point // M.mark < p})
    exact greatest later above
  · intro x greatest
    let u := OrderDual.ofDual x
    exact (not_or.mp nonBeat).1 ⟨u.val,u.property,fun q above =>
      greatest (OrderDual.toDual (⟨q,above⟩ : {p : M.Point // M.mark < p}))⟩

theorem actual_ten_upper_from_given_dual_link
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (geometry : UpperLinkGeometry M 0 10 2)
    (actual : HasAtlasProfile M a i b j) {r : Rows} {ab : StrictOrder 10 r}
    (upper : CategoryOrder ab ≃o {x : M.Point // M.mark < x}ᵒᵈ) :
    ∃ up : Fin 2 → Nat, (∀ t, up t ∈ ideals 10 r) ∧
      let rows := Attachment.rows 0 10 2 [] r [0,0] (fun _ => 0) up
      rowMarkedIrreducible rows (Attachment.mark 0 10 2) = true ∧
      ∃ order : StrictOrder 13 rows, MarkedIsomorphic (ofRows order (Attachment.mark 0 10 2)) M := by
  let L := {x : M.Point // x < M.mark}
  let O := {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x}
  have isMin := (ten_upper_actual_dual_link_and_outsiders M geometry actual).2.2
  have zero := geometry.2.1
  have two := geometry.2.2.2.1
  let _ : IsEmpty L := ⟨fun x => by
    have positive : 0 < Nat.card L := Nat.card_pos_iff.mpr ⟨⟨x⟩,inferInstance⟩
    change Nat.card L = 0 at zero
    omega⟩
  let bl : StrictOrder 0 [] := orderCheck_sound (by decide +kernel)
  let _ : IsEmpty (CategoryOrder bl) := ⟨fun x => Fin.elim0 (show Fin 0 from x)⟩
  let lower : CategoryOrder bl ≃o L :=
    ⟨Equiv.equivOfIsEmpty _ _,fun {x} => Fin.elim0 (show Fin 0 from x)⟩
  let outsideOrder : StrictOrder 2 [0,0] := orderCheck_sound (by decide +kernel)
  let _ : Fintype O := Fintype.ofFinite _
  let indices : O ≃ Fin 2 :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans two)
  have antichain (x y : CategoryOrder outsideOrder) : x ≤ y ↔ x = y := by
    let p : Fin 2 := x
    let q : Fin 2 := y
    change p = q ∨ strict [0,0] p q = true ↔ p = q
    have none (u v : Fin 2) : strict [0,0] u v = false := by
      revert u v
      decide +kernel
    simp only [none,Bool.false_eq_true,or_false]
  let outsiders : CategoryOrder outsideOrder ≃o O := ⟨indices.symm,fun {x y} => by
    rw [antichain]
    exact ⟨fun h => indices.symm.injective (le_antisymm h (isMin (indices.symm y) h)),
      fun h => le_of_eq (congrArg indices.symm h)⟩⟩
  obtain ⟨down,up,legalDown,legalUp,order,iso,mark⟩ :=
    Attachment.covers_actual lower upper outsiders size
  have downZero : down = fun _ => 0 := by
    funext t
    have bounds := ((mem_ideals_iff (down t)).mp (legalDown t)).1
    change down t < 1 at bounds
    omega
  subst down
  have same : MarkedIsomorphic (ofRows order (Attachment.mark 0 10 2)) M := ⟨iso,mark⟩
  exact ⟨up,legalUp,rowMarkedIrreducible_of_markedIso order _ same geometry.1,order,same⟩

theorem actual_ten_upper_from_dual_link_roster {roster : List Rows}
    (coverage : CoversDownBeatFreeOrders 10 roster)
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (size : Nat.card M.Point = 13) (geometry : UpperLinkGeometry M 0 10 2)
    (actual : HasAtlasProfile M a i b j) :
    ∃ r ∈ roster, ∃ up : Fin 2 → Nat, (∀ t, up t ∈ ideals 10 r) ∧
      let rows := Attachment.rows 0 10 2 [] r [0,0] (fun _ => 0) up
      rowMarkedIrreducible rows (Attachment.mark 0 10 2) = true ∧
      ∃ order : StrictOrder 13 rows, MarkedIsomorphic (ofRows order (Attachment.mark 0 10 2)) M := by
  let U := {x : M.Point // M.mark < x}
  obtain ⟨noDown,_,_⟩ := ten_upper_actual_dual_link_and_outsiders M geometry actual
  have exactly : Nat.card Uᵒᵈ = 10 := geometry.2.2.1
  obtain ⟨r,inRoster,ab,⟨upper⟩⟩ := coverage Uᵒᵈ exactly noDown
  obtain ⟨up,legal,filter,order,same⟩ :=
    actual_ten_upper_from_given_dual_link M size geometry actual upper
  exact ⟨r,inRoster,up,legal,filter,order,same⟩

#print axioms ten_upper_actual_dual_link_and_outsiders
#print axioms actual_ten_upper_from_dual_link_roster

end FiniteTopology.MarkedOrder.ThirteenOneSide
