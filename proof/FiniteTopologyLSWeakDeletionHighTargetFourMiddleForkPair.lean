module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetFourMiddleObstructions
public import FiniteTopologyLSWeakDeletionHighTargetFourMiddleStructure
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddle
public import FiniteTopologyLSWeakDeletionHighTargetTwoMinimumPairs
public import FiniteTopologyObstructionStructure
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

/-- In both four-middle fork shapes, no source categorical chart can
cover two distinct maxima at tight target category. -/
theorem two_maxima_separated_of_weakDeletion_four_middle_fork
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ z : C, ¬ (IsMin z ∧ IsMax z))
    (fewMinima : (minima C).card ≤ 2) (f : FourMiddleFork C)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  let sup (y : C) := (middle C).filter (· < y)
  have inSup {z y : C} : z ∈ sup y ↔ IsMiddle z ∧ z < y := by simp [sup, mem_middle]
  have allBelow {p z : C} (pm : IsMin p) (nonmin : ¬ IsMin z) : p < z :=
    every_minimum_below_of_two_minima core fewMinima pm nonmin
  have an : ¬ IsMin a := fun h => noIsolated a ⟨h, am⟩
  have bn : ¬ IsMin b := fun h => noIsolated b ⟨h, bm⟩
  obtain ⟨p, q, pq, pm, qm, pa, qa⟩ := exists_two_minima_below core an
  have pb := allBelow pm bn
  have qb := allBelow qm bn
  have competing {r s : C} (rs : r < s) : ∃ z : C, z < s ∧ ¬ z ≤ r := by
    by_contra! greatest
    exact (core s).2 ⟨r, rs, greatest⟩
  have ij : f.i < f.j := (f.strict f.iMiddle f.jMiddle).mpr ⟨Or.inl rfl, Or.inl rfl⟩
  have kj : f.k < f.j := (f.strict f.kMiddle f.jMiddle).mpr ⟨Or.inr rfl, Or.inl rfl⟩
  have kl (il : f.i < f.l) : f.k < f.l :=
    (f.strict f.kMiddle f.lMiddle).mpr ⟨Or.inr rfl, Or.inr ⟨rfl, il⟩⟩
  have forceL {y : C} (jy : f.j < y) : f.l < y := by
    obtain ⟨z, zy, zj⟩ := competing jy
    have zm : IsMiddle z := ⟨fun min => zj (allBelow min f.jMiddle.1).le, fun max => max.not_lt zy⟩
    rcases f.allMiddle zm with eq | eq | eq | eq
    · exact (zj (eq.symm ▸ ij.le)).elim
    · exact (zj (eq.symm ▸ kj.le)).elim
    · exact (zj eq.le).elim
    · exact eq ▸ zy
  have forceJ {y : C} (ly : f.l < y) (complete : f.i < f.l) : f.j < y := by
    obtain ⟨z, zy, zl⟩ := competing ly
    have zm : IsMiddle z := ⟨fun min => zl (allBelow min f.lMiddle.1).le, fun max => max.not_lt zy⟩
    rcases f.allMiddle zm with eq | eq | eq | eq
    · exact (zl (eq.symm ▸ complete.le)).elim
    · exact (zl (eq.symm ▸ (kl complete).le)).elim
    · exact eq ▸ zy
    · exact (zl eq.le).elim
  have many (y : C) (nonempty : (sup y).Nonempty) : 2 ≤ (sup y).card := by
    obtain ⟨i, hi⟩ := nonempty
    obtain ⟨im, iy⟩ := inSup.mp hi
    obtain ⟨j, jy, ji⟩ := competing iy
    have jm : IsMiddle j := ⟨fun min => ji (allBelow min im.1).le, fun max => max.not_lt jy⟩
    exact Finset.one_lt_card.mpr ⟨j, inSup.mpr ⟨jm, jy⟩, i, hi, fun eq => ji eq.le⟩
  have free {y : C} (no : sup y = ∅) (z : C) : ¬ (p < z ∧ z < y) := by
    rintro ⟨pz, zy⟩
    have mem := inSup.mpr ⟨⟨fun m => m.not_lt pz, fun m => m.not_lt zy⟩, zy⟩
    rw [no] at mem
    simp at mem
  by_cases ea : sup a = ∅
  · exact d.not_categoricalOpen_free_edge_rectangle weak pq ab pm am
      pa pb.le qa.le qb.le (free ea) ha hb
  by_cases eb : sup b = ∅
  · exact d.not_categoricalOpen_free_edge_rectangle weak pq ab.symm pm bm
      pb pa.le qb.le qa.le (free eb) hb ha
  let overlap := sup a ∩ sup b
  have allWhenJ {y z : C} (jy : f.j < y) (zm : IsMiddle z) : z < y := by
    rcases f.allMiddle zm with eq | eq | eq | eq
    · exact eq.symm ▸ ij.trans jy
    · exact eq.symm ▸ kj.trans jy
    · exact eq.symm ▸ jy
    · exact eq.symm ▸ forceL jy
  have overlapPos : overlap.Nonempty := by
    by_cases aj : f.j < a
    · obtain ⟨z, zb⟩ := Finset.nonempty_iff_ne_empty.mpr eb
      exact ⟨z, Finset.mem_inter.mpr ⟨inSup.mpr ⟨(inSup.mp zb).1,
        allWhenJ aj (inSup.mp zb).1⟩, zb⟩⟩
    by_cases bj : f.j < b
    · obtain ⟨z, za⟩ := Finset.nonempty_iff_ne_empty.mpr ea
      exact ⟨z, Finset.mem_inter.mpr ⟨za, inSup.mpr ⟨(inSup.mp za).1,
        allWhenJ bj (inSup.mp za).1⟩⟩⟩
    by_contra empty
    have no := Finset.not_nonempty_iff_eq_empty.mp empty
    have short : (sup a ∪ sup b).card ≤ 3 := by
      have sub : (sup a ∪ sup b) ⊆ ({f.i, f.k, f.l} : Finset C) := by
        intro z zin
        have zm := (Finset.mem_union.mp zin).elim (fun h => (inSup.mp h).1) (fun h => (inSup.mp h).1)
        rcases f.allMiddle zm with eq | eq | eq | eq
        · simp [eq]
        · simp [eq]
        · subst z
          rcases Finset.mem_union.mp zin with za | zb
          · exact (aj (inSup.mp za).2).elim
          · exact (bj (inSup.mp zb).2).elim
        · simp [eq]
      exact (Finset.card_le_card sub).trans (by simp [f.ik, f.il, f.kl])
    have ca := many a (Finset.nonempty_iff_ne_empty.mpr ea)
    have cb := many b (Finset.nonempty_iff_ne_empty.mpr eb)
    have sum := Finset.card_union_add_card_inter (sup a) (sup b)
    change _ + overlap.card = _ at sum
    rw [no, Finset.card_empty] at sum
    omega
  have wide : 1 < overlap.card := by
    by_contra! one
    obtain ⟨i, hi⟩ := overlapPos
    obtain ⟨ia, ib⟩ := Finset.mem_inter.mp hi
    have greatest (z : C) (za : z ≤ a) (zb : z ≤ b) : z ≤ i := by
      by_cases zm : IsMin z
      · exact (allBelow zm (inSup.mp ia).1.1).le
      have za' : z < a := lt_of_le_of_ne za (fun eq => ab (le_antisymm (eq ▸ zb) (am (eq ▸ zb))))
      have zb' : z < b := lt_of_le_of_ne zb (fun eq => ab (le_antisymm (bm (eq ▸ za)) (eq ▸ za)))
      have zmid : IsMiddle z := ⟨zm, fun h => h.not_lt za'⟩
      have mem : z ∈ overlap := Finset.mem_inter.mpr
        ⟨inSup.mpr ⟨zmid, za'⟩, inSup.mpr ⟨zmid, zb'⟩⟩
      exact (Finset.card_le_one.mp one z mem i hi).le
    have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair am bm ab
      (contractible_pair_union_of_greatest_common_lower
        (inSup.mp ia).2.le (inSup.mp ib).2.le greatest)
    have nonzero : 0 < (maxima C).card := Finset.card_pos.mpr ⟨a, mem_maxima.mpr am⟩
    exact ordinary.2 _ (by omega) cover
  have freeBelow {r s y : C} (rm : IsMiddle r) (sm : IsMiddle s) (rs : r < s)
      (sy : s < y) (small : ¬ f.j < y) : False := by
    rcases ((f.strict rm sm).mp rs).2 with eq | ⟨eq, complete⟩
    · exact small (eq ▸ sy)
    · exact small (forceJ (eq ▸ sy) complete)
  have smallTipPair {A B : C} (maxA : IsMax A) (ne : A ≠ B) (small : ¬ f.j < A)
      {i j : C} (im : IsMiddle i) (jm : IsMiddle j) (ij : i ≠ j)
      (iA : i < A) (iB : i < B) (jA : j < A) (jB : j < B)
      (hA : WithLowerSet.toLowerSet (d.toSource A) ∈ U)
      (hB : WithLowerSet.toLowerSet (d.toSource B) ∈ U) : ¬ IsCategoricalOpen U := by
    have pi := allBelow pm im.1
    have pCover : p ⋖ i := ⟨pi, fun z pz zi =>
      freeBelow ⟨fun h => h.not_lt pz, fun h => h.not_lt zi⟩ im zi iA small⟩
    have ACover : i ⋖ A := ⟨iA, fun z iz zA =>
      freeBelow im ⟨fun h => h.not_lt iz, fun h => h.not_lt zA⟩ iz zA small⟩
    exact d.not_categoricalOpen_free_triangle_octahedron weak pq ij ne pm maxA
      pCover ACover pi (allBelow pm jm.1) (allBelow qm im.1) (allBelow qm jm.1)
      iA iB jA jB hA hB
  obtain ⟨i, hi, j, hj, ijNe⟩ := Finset.one_lt_card.mp wide
  obtain ⟨ia, ib⟩ := Finset.mem_inter.mp hi
  obtain ⟨ja, jb⟩ := Finset.mem_inter.mp hj
  by_cases aj' : f.j < a
  · by_cases bj' : f.j < b
    · by_cases complete : f.i < f.l
      · have noFive {r s t u v : C} (rs : r < s) (st : s < t) (tu : t < u) (uv : u < v) : False := by
          have sm : IsMiddle s := ⟨fun h => h.not_lt rs, fun h => h.not_lt st⟩
          have tm : IsMiddle t := ⟨fun h => h.not_lt st, fun h => h.not_lt tu⟩
          have um : IsMiddle u := ⟨fun h => h.not_lt tu, fun h => h.not_lt uv⟩
          have upper := ((f.strict sm tm).mp st).2
          have lower := ((f.strict tm um).mp tu).1
          rcases upper with high | ⟨high, _⟩
          · rcases lower with low | low
            · exact f.ij (low.symm.trans high)
            · exact f.kj (low.symm.trans high)
          · rcases lower with low | low
            · exact f.il (low.symm.trans high)
            · exact f.kl (low.symm.trans high)
        exact d.not_categoricalOpen_four_layer_two_tip weak noFive pq f.ik f.jl ab
          (allBelow pm f.iMiddle.1) (allBelow pm f.kMiddle.1)
          (allBelow qm f.iMiddle.1) (allBelow qm f.kMiddle.1)
          ij complete kj (kl complete) aj' bj' (forceL aj') (forceL bj') ha hb
      · have pl := allBelow pm f.lMiddle.1
        have la := forceL aj'
        have pCover : p ⋖ f.l := ⟨pl, fun z pz zl => by
          have zm : IsMiddle z := ⟨fun h => h.not_lt pz, fun h => h.not_lt zl⟩
          rcases ((f.strict zm f.lMiddle).mp zl).2 with eq | ⟨_, il⟩
          · exact f.jl eq.symm
          · exact complete il⟩
        have aCover : f.l ⋖ a := ⟨la, fun z lz za => by
          have zm : IsMiddle z := ⟨fun h => h.not_lt lz, fun h => h.not_lt za⟩
          rcases ((f.strict f.lMiddle zm).mp lz).1 with eq | eq
          · exact f.il eq.symm
          · exact f.kl eq.symm⟩
        exact d.not_categoricalOpen_free_triangle_octahedron weak pq f.jl.symm ab pm am
          pCover aCover pl (allBelow pm f.jMiddle.1) (allBelow qm f.lMiddle.1) (allBelow qm f.jMiddle.1)
          la (forceL bj') aj' bj' ha hb
    · exact smallTipPair bm ab.symm bj' (inSup.mp ib).1 (inSup.mp jb).1 ijNe
        (inSup.mp ib).2 (inSup.mp ia).2 (inSup.mp jb).2 (inSup.mp ja).2 hb ha
  · exact smallTipPair am ab aj' (inSup.mp ia).1 (inSup.mp ja).1 ijNe
      (inSup.mp ia).2 (inSup.mp ib).2 (inSup.mp ja).2 (inSup.mp jb).2 ha hb

end FiniteTopology
