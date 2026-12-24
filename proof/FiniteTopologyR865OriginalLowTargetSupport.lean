module

public import FiniteTopologyR865EndpointOfMarkedProfile
public import FiniteTopologyModernSevenHeightOneProfiles
public import FiniteTopologyModernHeightOneSecondCover
public import FiniteTopologySmallLSHeightOneEdgeBound
public import FiniteTopologyLSFirstSubdivisionBeatCover
public import FiniteTopologyGreedyWeakCheck
public import FiniteTopologyWeakDeletionComponentEquivalence
public import ThirteenShallowEightSevenDenseNegative
import all FiniteTopologyModernSharpDropProof

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets

open Set Topology
open WeakTwoPairedDropFamily WeakTwoBlockDrop

set_option maxHeartbeats 0
set_option maxRecDepth 95000

local instance {n : Nat} {r : Rows} (h : StrictOrder n r) : Fintype (CategoryOrder h) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (h : StrictOrder n r) : DecidableEq (CategoryOrder h) :=
  inferInstanceAs (DecidableEq (Fin n))

def labelLE {n : Nat} (rows : Rows) (x y : Fin n) : Prop :=
  x = y ∨ strict rows x y = true

instance {n : Nat} (rows : Rows) : DecidableRel (@labelLE n rows) :=
  fun _ _ => by unfold labelLE; infer_instance

/-- A checked set of tips with a common second predecessor gives a lower
bound by binary rectangles. A positive cover attains that bound. -/
theorem ordinary_of_cover_and_tips {n d : Nat} {rows : Rows} (ord : StrictOrder n rows)
    (pieces : List CategoricalPiece)
    (piecesCount : pieces.length = d) (checked : checkCategoricalPieces n rows pieces = true)
    (origin second : Fin n) (distinct : second ≠ origin) (tips : Fin d → Fin n)
    (different : Function.Injective tips)
    (origin_ne_tips : ∀ i, origin ≠ tips i)
    (origin_is_min : ∀ x, labelLE rows x origin → x = origin)
    (tips_are_max : ∀ i x, labelLE rows (tips i) x → x = tips i)
    (no_middle : ∀ i x, labelLE rows origin x → labelLE rows x (tips i) →
      x = origin ∨ x = tips i)
    (under : ∀ i, labelLE rows origin (tips i) ∧ labelLE rows second (tips i)) :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) d := by
  have cover := checkCategoricalPieces_sound ord (pieces := pieces) checked
  rw [piecesCount] at cover
  refine ⟨cover, fun k small smaller => (Nat.not_le_of_lt small) ?_⟩
  exact rectangle_bound (P := CategoryOrder ord) tips origin second (fun i => edgeWeight origin (tips i))
    (fun i _ _ _ xy yz => edgeWeight_triangle (P := CategoryOrder ord) origin (tips i) (origin_ne_tips i)
      origin_is_min (tips_are_max i) (no_middle i) xy yz)
    under (fun i j ne => by
      have reverse : tips j ≠ tips i := fun h => ne (different h.symm)
      have self : edgeWeight (P := CategoryOrder ord) origin (tips i) origin (tips i) = 1 := by
        unfold edgeWeight
        exact if_pos ⟨rfl, rfl⟩
      have otherTip : edgeWeight (P := CategoryOrder ord) origin (tips i) origin (tips j) = 0 := by
        unfold edgeWeight
        exact if_neg (fun e => reverse e.2)
      have otherOrigin : edgeWeight (P := CategoryOrder ord) origin (tips i) second (tips i) = 0 := by
        unfold edgeWeight
        exact if_neg (fun e => distinct e.1)
      have both : edgeWeight (P := CategoryOrder ord) origin (tips i) second (tips j) = 0 := by
        unfold edgeWeight
        exact if_neg (fun e => distinct e.1)
      simp only [rectangle, self, otherTip, otherOrigin, both, sub_zero, add_zero]
      decide +kernel) smaller

noncomputable def deleteMarkOrderIso {n : Nat} {r s : Rows}
    (source : StrictOrder (n+1) r) (target : StrictOrder n s) (mark : Fin (n+1))
    (checked : ∀ a b : Fin n, labelLE r (mark.succAbove a) (mark.succAbove b) ↔ labelLE s a b) :
    CategoryOrder target ≃o {x : CategoryOrder source // x ≠ mark} := by
  let f (x : CategoryOrder target) : {x : CategoryOrder source // x ≠ mark} :=
    ⟨mark.succAbove x, Fin.succAbove_ne _ _⟩
  refine ⟨Equiv.ofBijective f ⟨fun _ _ eq => Fin.succAbove_right_injective (congrArg Subtype.val eq), ?_⟩,
    ?_⟩
  · intro x
    obtain ⟨y, eq⟩ := Fin.exists_succAbove_eq x.property
    exact ⟨y, Subtype.ext eq⟩
  · exact checked _ _

theorem addBeatProfile {n w s d j : Nat} {sourceRows targetRows : Rows}
    (source : StrictOrder (n+1) sourceRows) (target : StrictOrder n targetRows)
    (mark : Fin (n+1))
    (beat : beatWithin sourceRows (List.range (n+1)) mark.val = true)
    (same : ∀ a b : Fin n,
      labelLE sourceRows (mark.succAbove a) (mark.succAbove b) ↔ labelLE targetRows a b)
    (profile : OrderCategoryDepthAt (CategoryOrder target) w s d j) :
    OrderCategoryDepthAt (CategoryOrder source) w s d j := by
  have verified := (beatWithin_full_iff source (show CategoryOrder source from mark)).mp beat
  exact (orderCategoryDepthAt_iff_of_beatDeletion verified).mpr
    (profile.of_orderIso (deleteMarkOrderIso source target mark same).symm)

def linked {n : Nat} (rows : Rows) (x y : Fin n) : Prop :=
  labelLE rows x y ∨ labelLE rows y x

instance {n : Nat} (rows : Rows) : DecidableRel (@linked n rows) :=
  fun _ _ => by unfold linked; infer_instance

theorem paths_of_three_steps {n : Nat} {r : Rows} (ord : StrictOrder n r) (base : Fin n)
    (checked : ∀ y : Fin n, ∃ u v : Fin n, linked r y u ∧ linked r u v ∧ linked r v base) :
    ∀ y : CategoryOrder ord, (comparabilitySetoid (CategoryOrder ord)).r y base := by
  intro y
  obtain ⟨u,v,first,second,third⟩ := checked y
  have step : (comparabilitySetoid (CategoryOrder ord)).r y u :=
    Relation.ReflTransGen.single first
  have next : (comparabilitySetoid (CategoryOrder ord)).r y v :=
    Relation.ReflTransGen.tail step second
  exact Relation.ReflTransGen.tail next third


theorem depthOne_of_cover {n b : Nat} {r : Rows} (ord : StrictOrder n r)
    (positive : 0 < n) (bLarge : 2 < b) (euler : orderEuler n r ≠ 1)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) b)
    (cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 b 1 :=
  TwelveDeepSevenEndpoints.profile_from_covers ord positive bLarge (Or.inl rfl)
    ordinary cover (fun impossible => False.elim ((by decide : (1 : Nat) ≠ 2) impossible)) euler

private theorem depthTwo_of_height_one {n b : Nat} {r : Rows} (ord : StrictOrder n r)
    (bLarge : 2 < b) (euler : orderEuler n r ≠ 1)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) b)
    (base : CategoryOrder ord)
    (paths : ∀ y, (comparabilitySetoid (CategoryOrder ord)).r y base)
    (height : HeightLEOne (CategoryOrder ord))
    (failure : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 b 2 := by
  letI : Nonempty (CategoryOrder ord) := ⟨base⟩
  have positive : 0 < n := Nat.zero_lt_of_lt (show (base : Fin n).val < n from base.isLt)
  have cover := secondSubdivision_hasCategoricalOpenCover_two_of_height_le_one base paths
    (fun _ _ _ ab bc => height ab bc)
  exact TwelveDeepSevenEndpoints.profile_from_covers ord positive bLarge (Or.inr rfl)
    ordinary cover (fun _ => failure) euler

theorem ordinary_by_pairs {n d : Nat} {r : Rows} (ord : StrictOrder n r)
    (short : ∀ a b c : Fin n, strict r a b = true → strict r b c = true → False)
    (tips : Fin d → Fin n) (injective : Function.Injective tips)
    (pairs : ∀ i j, i ≠ j →
      ∃ x y : Fin n, x ≠ y ∧ strict r x (tips i) = true ∧ strict r x (tips j) = true ∧
        strict r y (tips i) = true ∧ strict r y (tips j) = true)
    (charts : List CategoricalPiece) (len : charts.length = d)
    (cover : checkCategoricalPieces n r charts = true) :
    HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) d := by
  have upper := checkCategoricalPieces_sound ord cover
  rw [len] at upper
  exact TwelveDeepSevenEndpoints.ordinary_of_height_one_clique ord tips injective short pairs upper

abbrev strictPairs := ThirteenShallowEightSeven.strictEdgeRoster

theorem graphDepthTwoWhole {n d : Nat} {r : Rows} (ord : StrictOrder n r)
    (large : 2 < d) (euler : orderEuler n r ≠ 1)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) d) (base : Fin n)
    (route : ∀ y : Fin n, ∃ u v : Fin n, linked r y u ∧ linked r u v ∧ linked r v base)
    (short : ∀ a b c : Fin n, strict r a b = true → strict r b c = true → False)
    (many : 2*n ≤ (strictPairs n r).card + 1) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 d 2 := by
  exact depthTwo_of_height_one ord large euler ordinary base (paths_of_three_steps ord base route)
    (fun a b c ab bc => short a b c ab bc)
    (ThirteenShallowEightSeven.no_first_cover_of_strict_edge_count ord
      (Nat.zero_lt_of_lt base.isLt) short many)

theorem packMarked {n a i b j : Nat} {r q : Rows}
    (source : StrictOrder (n+1) r) (target : StrictOrder n q) (mark : Fin (n+1))
    (different : (a,i) ≠ (b,j)) (base : CategoryOrder target)
    (paths : ∀ y, (comparabilitySetoid (CategoryOrder target)).r y base)
    (weakChecked : greedyWeakCheck r (List.range (n+1)) mark.val = true)
    (same : ∀ x y : Fin n, labelLE r (mark.succAbove x) (mark.succAbove y) ↔ labelLE q x y)
    (before : OrderCategoryDepthAt (CategoryOrder source) 2 2 a i)
    (after : OrderCategoryDepthAt (CategoryOrder target) 2 2 b j) :
    ConnectedWeakTwoNonDiagonalProfileAt (n+1) a i b j := by
  let P := CategoryOrder source
  let x : P := mark
  have point : IsWeakPoint x := (weakWithin_iff_isWeakPoint source x).mp
    ((greedyWeakCheck_iff source List.nodup_range (fun _ => List.mem_range.mp) mark.val).mp weakChecked)
  let e := deleteMarkOrderIso source target mark same
  have connected : orderComponentCount P = 1 :=
    ((orderComponentCount_delete_weakPoint x point).symm.trans
      (orderComponentCount_congr e).symm).trans (orderComponentCount_eq_one_of_connected base paths)
  exact ⟨different,P,inferInstance,inferInstance,inferInstance,x,
    Nat.card_eq_fintype_card.trans (Fintype.card_fin (n+1)),connected,point,before,
    after.of_orderIso e.symm⟩

theorem graphDepthTwo {n d : Nat} {r : Rows} (ord : StrictOrder n r)
    (large : 2 < d) (euler : orderEuler n r ≠ 1)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) d) (base : Fin n)
    (route : ∀ y : Fin n, ∃ u v : Fin n,
      linked r y u ∧ linked r u v ∧ linked r v base)
    (short : ∀ a b c : Fin n, strict r a b = true → strict r b c = true → False)
    (lo hi : Finset (Fin n)) (present : lo.Nonempty)
    (edges : ∀ x ∈ lo, ∀ y ∈ hi, strict r x y = true)
    (density : 2*(lo.card+hi.card) ≤ lo.card*hi.card+1) :
    OrderCategoryDepthAt (CategoryOrder ord) 2 2 d 2 := by
  have height : HeightLEOne (CategoryOrder ord) := fun a b c ab bc => short a b c ab bc
  have noFirst : ¬ HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision (CategoryOrder ord))) 2 :=
    no_two_open_cover_of_firstSubdivision_complete_bipartite
      (P := CategoryOrder ord) height lo hi present (fun x hx y hy => edges x hx y hy) density
  exact depthTwo_of_height_one ord large euler ordinary base
    (paths_of_three_steps ord base route) height noFirst


#print axioms ordinary_of_cover_and_tips
#print axioms orderCategoryDepthAt_iff_of_beatDeletion
#print axioms graphDepthTwo
#print axioms graphDepthTwoWhole
#print axioms packMarked

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.LegacyLowTargets
