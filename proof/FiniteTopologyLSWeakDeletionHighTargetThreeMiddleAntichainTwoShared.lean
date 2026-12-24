module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetCommonContractible
public import FiniteTopologyLSWeakDeletionHighTargetLowerHexagon
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleThreeMinima
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetTwoMiddleTight
public import FiniteTopologyLSWeakDeletionHighTargetTwoSharedMiddleContract
public import FiniteTopologyObstructionStructure
public import FiniteTopologySmallLSComponents
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

/-- A pair of maxima sharing at least two middle points in the antichain
is separated whenever the ordinary category is tight. -/
theorem two_maxima_separated_of_shared_middle_antichain_pair
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C) (fewMinima : (minima C).card ≤ 3)
    (anti : ∀ {y z : C}, IsMiddle y → IsMiddle z → ¬ y < z)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b i j : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    (im : IsMiddle i) (jm : IsMiddle j) (ij : i ≠ j)
    (ia : i < a) (ib : i < b) (ja : j < a) (jb : j < b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) :
    ¬ IsCategoricalOpen U := by
  classical
  intro categorical
  have noTetra {p q r s : C} (pq : p < q) (qr : q < r) (rs : r < s) : False :=
    anti ⟨fun m => m.not_lt pq, fun m => m.not_lt qr⟩ ⟨fun m => m.not_lt qr, fun m => m.not_lt rs⟩ qr
  have common {h k : C} (hm : IsMiddle h) (km : IsMiddle k) (hk : h ≠ k)
      (ha' : h < a) (hb' : h < b) (ka' : k < a) (kb' : k < b) :
      ∃ p : C, IsMin p ∧ p < h ∧ p < k ∧ ∀ q, IsMin q → q < h → q < k → q = p := by
    obtain ⟨p, pm, ph, pk⟩ := common_minimum_of_at_most_three_minima core fewMinima hm.1 km.1
    refine ⟨p, pm, ph, pk, fun q _ qh qk => ?_⟩
    exact Classical.byContradiction fun ne =>
      d.not_categoricalOpen_octahedron weak noTetra (fun eq => ne eq.symm) hk ab
        ph pk qh qk ha' hb' ka' kb' ha hb categorical
  obtain ⟨p, pm, pi, pj, onlyP⟩ := common im jm ij ia ib ja jb
  let low (z : C) := (minima C).filter (· < z)
  have many (z : C) (zm : IsMiddle z) : 2 ≤ (low z).card := by
    obtain ⟨u, v, uv, um, vm, uz, vz⟩ := exists_two_minima_below core zm.1
    exact card_two_of_mem_distinct
      (Finset.mem_filter.mpr ⟨mem_minima.mpr um, uz⟩)
      (Finset.mem_filter.mpr ⟨mem_minima.mpr vm, vz⟩) uv
  have lowUnion : low i ∪ low j = minima C := by
    have subset : low i ∪ low j ⊆ minima C :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    apply Finset.eq_of_subset_of_card_le subset
    have one : (low i ∩ low j).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      have first := Finset.mem_inter.mp hu
      have second := Finset.mem_inter.mp hv
      have up := onlyP u (mem_minima.mp (Finset.mem_filter.mp first.1).1)
        (Finset.mem_filter.mp first.1).2 (Finset.mem_filter.mp first.2).2
      have vp := onlyP v (mem_minima.mp (Finset.mem_filter.mp second.1).1)
        (Finset.mem_filter.mp second.1).2 (Finset.mem_filter.mp second.2).2
      exact up.trans vp.symm
    have total := Finset.card_union_add_card_inter (low i) (low j)
    have li := many i im
    have lj := many j jm
    omega
  by_cases third : ∃ k : C, IsMiddle k ∧ k < a ∧ k < b ∧ k ≠ i ∧ k ≠ j
  · obtain ⟨k, km, ka, kb, ki, kj⟩ := third
    obtain ⟨q, qm, qj, qk, onlyQ⟩ := common jm km kj.symm ja jb ka kb
    obtain ⟨r, rm, rk, ri, onlyR⟩ := common km im ki ka kb ia ib
    have noAll {z : C} (zm : IsMin z) (zi : z < i) (zj : z < j) (zk : z < k) : False := by
      have zMember : z ∈ low k := Finset.mem_filter.mpr ⟨mem_minima.mpr zm, zk⟩
      have more := many k km
      have remaining : 0 < ((low k).erase z).card := by
        rw [Finset.card_erase_of_mem zMember]
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp remaining
      obtain ⟨wz, wk⟩ := Finset.mem_erase.mp hw
      obtain ⟨wm, wk'⟩ := Finset.mem_filter.mp wk
      have inUnion : w ∈ low i ∪ low j := lowUnion.symm ▸ wm
      rcases Finset.mem_union.mp inUnion with wi | wj
      · exact wz ((onlyR w (mem_minima.mp wm) wk' (Finset.mem_filter.mp wi).2).trans
          (onlyR z zm zk zi).symm)
      · exact wz ((onlyQ w (mem_minima.mp wm) (Finset.mem_filter.mp wj).2 wk').trans
          (onlyQ z zm zj zk).symm)
    have pq : p ≠ q := fun eq => noAll pm pi pj (eq.symm ▸ qk)
    have pr : p ≠ r := fun eq => noAll pm pi pj (eq.symm ▸ rk)
    exact d.not_categoricalOpen_lower_hexagon weak noTetra pq pr ij ki.symm ab
      pi pj qj qk rk ri ia ib ja jb ka kb ha hb categorical
  · have only (z : C) (zm : IsMiddle z) (za : z ≤ a) (zb : z ≤ b) : z = i ∨ z = j := by
      apply Classical.byContradiction
      intro neither
      have za' : z < a := lt_of_le_of_ne za (fun eq => zm.2 (eq.symm ▸ am))
      have zb' : z < b := lt_of_le_of_ne zb (fun eq => zm.2 (eq.symm ▸ bm))
      exact third ⟨z, zm, za', zb', fun eq => neither (Or.inl eq), fun eq => neither (Or.inr eq)⟩
    have h := contractible_common_of_two_shared_middle_one_shared_minimum core fewMinima
      im jm only am ab ia ib ja jb pm pi pj onlyP
    have chart := contractible_pair_union_of_contractible_common_lower h
    have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair am bm ab chart
    have positive : 0 < (maxima C).card := Finset.card_pos.mpr ⟨a, mem_maxima.mpr am⟩
    exact ordinary.2 _ (by omega) cover

end FiniteTopology
