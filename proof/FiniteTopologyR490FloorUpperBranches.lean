module

public import FiniteTopologyR490FloorMaxima
public import FiniteTopologyModernSharpDropProof
import all FiniteTopologyModernSharpDropProof

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open Topology


private theorem rectangle_bound {P : Type} [PartialOrder P] [Finite P] {d : Nat}
    (a : Fin d → P) (org mid : P)
    (wt : Fin d → P → P → ZMod 2)
    (tri : ∀ i {x y z : P}, x ≤ y → y ≤ z → wt i x y + wt i y z = wt i x z)
    (below : ∀ i, org ≤ a i ∧ mid ≤ a i)
    (nonzero : ∀ i j, i ≠ j → rectangle (wt i) org mid (a i) (a j) ≠ 0)
    {k : Nat} (cover : HasCategoricalOpenCover (WithLowerSet P) k) : d ≤ k := by
  classical
  obtain ⟨U, categorical, covered⟩ := cover
  choose index belongs using fun i : Fin d => covered (WithLowerSet.toLowerSet (a i))
  have inj : Function.Injective index := by
    intro i j eq
    by_contra ne
    exact nonzero i j ne (categoricalOpen_rectangle_eq_zero (wt i) (tri i)
      (categorical (index i)) (belongs i) (eq.symm ▸ belongs j)
      (below i).1 (below j).1 (below i).2 (below j).2)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective index inj

variable {P : Type} [PartialOrder P]

private noncomputable def weight (root : P) (zone : P → Bool) (x y : P) : ZMod 2 := by
  classical
  exact if x = root ∧ root < y ∧ zone y = true then 1 else 0

private theorem weight_triangle (root : P) (zone : P → Bool)
    (minimal : ∀ x, x ≤ root → x = root)
    (invariant : ∀ {y z}, root < y → y ≤ z → zone y = zone z)
    {x y z : P} (xy : x ≤ y) (yz : y ≤ z) :
    weight root zone x y + weight root zone y z = weight root zone x z := by
  classical
  by_cases eqY : y = root
  · subst y
    rw [minimal x xy]
    simp [weight]
  by_cases eqX : x = root
  · subst x
    have ylt : root < y := lt_of_le_of_ne xy (fun h => eqY h.symm)
    have zlt : root < z := ylt.trans_le yz
    simp [weight, ylt, zlt, eqY, invariant ylt yz]
  · simp [weight, eqX, eqY]

/-- Distinct branches above one minimum suspend binary rectangle
obstructions for tips with a second common predecessor. -/
theorem cover_lower_of_upper_branches [Finite P] {d k : Nat}
    (root other : P) (different : other ≠ root) (tips : Fin d → P)
    (zone : Fin d → P → Bool)
    (minimal : ∀ x, x ≤ root → x = root)
    (invariant : ∀ i {y z}, root < y → y ≤ z → zone i y = zone i z)
    (firstBelow : ∀ i, root < tips i) (secondBelow : ∀ i, other ≤ tips i)
    (own : ∀ i, zone i (tips i) = true)
    (separate : ∀ i j, i ≠ j → zone i (tips j) = false)
    (cover : HasCategoricalOpenCover (WithLowerSet P) k) : d ≤ k := by
  classical
  refine rectangle_bound tips root other (fun i => weight root (zone i))
    (fun i _ _ _ xy yz => weight_triangle root (zone i) minimal (invariant i) xy yz)
    (fun i => ⟨(firstBelow i).le, secondBelow i⟩) ?_ cover
  intro i j differentTips
  simp [rectangle, weight, firstBelow, own, separate i j differentTips, different]

private theorem zone_iff {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (root tip z : CategoryOrder ord) :
    zoneCheck r root tip z = true ↔ root < z ∧ z ≤ tip := by
  simp only [zoneCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact Iff.rfl

private theorem zone_invariant {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (root tip : CategoryOrder ord) (closed : zoneClosed r root tip = true)
    {y z : CategoryOrder ord} (above : root < y) (more : y ≤ z) :
    zoneCheck r root tip y = zoneCheck r root tip z := by
  by_cases eq : y = z
  · rw [eq]
  have orderMore : strict r y.val z.val = true := lt_of_le_of_ne more eq
  have command := List.all_eq_true.mp (List.all_eq_true.mp closed y (List.mem_finRange y)) z
    (List.mem_finRange z)
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    simpa [yes, orderMore] using command
  · intro yes
    exact (zone_iff ord root tip y).mpr
      ⟨above, more.trans ((zone_iff ord root tip z).mp yes).2⟩

theorem branchFloorCheck_sound {n d k : Nat} {r : Rows} (ord : StrictOrder n r)
    (checked : branchFloorCheck n d r = true)
    (cover : HasCategoricalOpenCover (WithLowerSet (CategoryOrder ord)) k) :
    d ≤ k := by
  classical
  obtain ⟨root, _, rootCheck⟩ := List.any_eq_true.mp checked
  obtain ⟨minimum, secondCheck⟩ := Bool.and_eq_true_iff.mp rootCheck
  obtain ⟨other, _, result⟩ := List.any_eq_true.mp secondCheck
  obtain ⟨ne, count⟩ := Bool.and_eq_true_iff.mp result
  have rootNE : root ≠ other := of_decide_eq_true ne
  have distinct : (show CategoryOrder ord from other) ≠ root := rootNE.symm
  let ts := tipsFor r root other
  have enough : d ≤ ts.length := of_decide_eq_true count
  let tip (i : Fin d) : CategoryOrder ord := ts.get (Fin.castLE enough i)
  have tipMember (i : Fin d) : (show Fin n from tip i) ∈ ts := List.get_mem ts _
  have tipOK (i : Fin d) := (List.mem_filter.mp (tipMember i)).2
  have frame (i : Fin d) :
      (show CategoryOrder ord from root) < tip i ∧
        (show CategoryOrder ord from other) < tip i ∧
        noSuccessor r (tip i) = true ∧ zoneClosed r root (tip i) = true := by
    obtain ⟨⟨first,second⟩, ⟨maximal,closed⟩⟩ := by
      simpa only [goodTip, Bool.and_eq_true] using tipOK i
    exact ⟨first,second,maximal,closed⟩
  have minRoot (x : CategoryOrder ord)
      (below : x ≤ (show CategoryOrder ord from root)) : x = root := by
    by_contra different
    have absence := List.all_eq_true.mp minimum x (List.mem_finRange x)
    have present : strict r x.val root.val = true := lt_of_le_of_ne below different
    simp [present] at absence
  have tipInjective : Function.Injective tip := by
    intro i j same
    have nodup : ts.Nodup := (List.nodup_finRange n).filter _
    have ij : Fin.castLE enough i = Fin.castLE enough j := nodup.get_inj_iff.mp same
    exact Fin.ext (congrArg (fun p : Fin ts.length => p.val) ij)
  have boundary (i j : Fin d) (ne : i ≠ j) :
      zoneCheck r root (tip i) (tip j) = false := by
    apply Bool.eq_false_iff.mpr
    intro full
    have le := ((zone_iff ord root (tip i) (tip j)).mp full).2
    have strict : strict r (tip j).val (tip i).val = true :=
      lt_of_le_of_ne le (fun e => ne (tipInjective e.symm))
    have absent := List.all_eq_true.mp (frame j).2.2.1 (tip i) (List.mem_finRange (tip i))
    simp [strict] at absent
  exact cover_lower_of_upper_branches (P := CategoryOrder ord) root other distinct tip (fun i z => zoneCheck r root (tip i) z)
    minRoot (fun i => zone_invariant ord root (tip i) (frame i).2.2.2)
    (fun i => (frame i).1) (fun i => (frame i).2.1.le)
    (fun i => (zone_iff ord root (tip i) (tip i)).mpr ⟨(frame i).1,le_rfl⟩)
    boundary cover

#print axioms cover_lower_of_upper_branches
#print axioms branchFloorCheck_sound


end FiniteTopology.R490FloorChecks
