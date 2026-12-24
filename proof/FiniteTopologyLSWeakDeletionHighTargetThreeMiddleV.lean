module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetFourMiddleObstructions
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddleLambda
public import FiniteTopologyObstructionStructure
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

set_option maxHeartbeats 800000 in
theorem two_maxima_separated_of_weakDeletion_three_middle_v
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ z : C, ¬ (IsMin z ∧ IsMax z))
    (fewMinima : (minima C).card ≤ 3)
    {i k j : C} (im : IsMiddle i) (km : IsMiddle k) (jm : IsMiddle j)
    (ij : i < j) (kj : k < j) (ik : i ≠ k) (notIK : ¬ i < k) (notKI : ¬ k < i)
    (allMiddle : ∀ ⦃z : C⦄, IsMiddle z → z = i ∨ z = k ∨ z = j)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  have competing {a b : C} (ab : a < b) : ∃ c : C, c < b ∧ ¬ c ≤ a := by
    by_contra! greatest
    exact (core b).2 ⟨a, ab, greatest⟩
  have mids_below_j {z : C} (zm : IsMiddle z) : z ≤ j := by
    rcases allMiddle zm with eq | eq | eq
    · exact eq.symm ▸ ij.le
    · exact eq.symm ▸ kj.le
    · exact eq.le
  obtain ⟨p, q, pq, pm, qm, pi, qi⟩ := exists_two_minima_below core im.1
  obtain ⟨t, jt⟩ := not_isMax_iff.mp jm.2
  obtain ⟨r, rt, rj⟩ := competing jt
  have rm : IsMin r := by
    by_contra notMin
    exact rj (mids_below_j ⟨notMin, fun h => h.not_lt rt⟩)
  have minList {z : C} (zm : IsMin z) : z = p ∨ z = q ∨ z = r := by
    have pr : p ≠ r := fun e => rj (e ▸ (pi.trans ij).le)
    have qr : q ≠ r := fun e => rj (e ▸ (qi.trans ij).le)
    have sub : ({p, q, r} : Finset C) ⊆ minima C := by
      intro y mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl | rfl
      · exact mem_minima.mpr pm
      · exact mem_minima.mpr qm
      · exact mem_minima.mpr rm
    have card : ({p,q,r} : Finset C).card = 3 := by simp [pq,pr,qr]
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    have yes := mem_minima.mpr zm
    rw [← eq] at yes
    simpa only [Finset.mem_insert, Finset.mem_singleton] using yes
  have pAndQ_of_two {z : C} (notMin : ¬ IsMin z) (noR : ¬r < z) : p < z ∧ q < z := by
    obtain ⟨v, w, vw, vm, wm, vz, wz⟩ := exists_two_minima_below core notMin
    rcases minList vm with vp | vq | vr
    · rcases minList wm with wp | wq | wr
      · exact (vw (vp.trans wp.symm)).elim
      · exact ⟨vp ▸ vz, wq ▸ wz⟩
      · exact (noR (wr ▸ wz)).elim
    · rcases minList wm with wp | wq | wr
      · exact ⟨wp ▸ wz, vq ▸ vz⟩
      · exact (vw (vq.trans wq.symm)).elim
      · exact (noR (wr ▸ wz)).elim
    · exact (noR (vr ▸ vz)).elim
  obtain ⟨pk, qk⟩ := pAndQ_of_two km.1 (fun h => rj (h.trans kj).le)
  have r_when_j {y : C} (jy : j < y) : r < y := by
    obtain ⟨z, zy, zj⟩ := competing jy
    have zm : IsMin z := by
      by_contra notMin
      exact zj (mids_below_j ⟨notMin, fun h => h.not_lt zy⟩)
    rcases minList zm with eq | eq | eq
    · exact (zj (eq.symm ▸ (pi.trans ij).le)).elim
    · exact (zj (eq.symm ▸ (qi.trans ij).le)).elim
    · exact eq ▸ zy
  have rFree {y : C} (z : C) : ¬ (r < z ∧ z < y) := by
    rintro ⟨rz, zy⟩
    have zm : IsMiddle z := ⟨fun h => h.not_lt rz, fun h => h.not_lt zy⟩
    exact rj (rz.le.trans (mids_below_j zm))
  have supportChoice {y : C} (someMid : ∃ z, IsMiddle z ∧ z < y) : i < y ∨ k < y := by
    obtain ⟨z, zm, zy⟩ := someMid
    rcases allMiddle zm with eq | eq | eq
    · exact Or.inl (eq ▸ zy)
    · exact Or.inr (eq ▸ zy)
    · exact Or.inl (ij.trans (eq ▸ zy))
  have pBelow {y : C} (someMid : ∃ z, IsMiddle z ∧ z < y) : p < y :=
    (supportChoice someMid).elim (fun iy => pi.trans iy) (fun ky => pk.trans ky)
  have bothIfNoR {y : C} (someMid : ∃ z, IsMiddle z ∧ z < y) (noR : ¬ r < y) :
      i < y ∧ k < y := by
    rcases supportChoice someMid with iy | ky
    · refine ⟨iy, ?_⟩
      obtain ⟨z, zy, zi⟩ := competing iy
      by_cases zm : IsMin z
      · rcases minList zm with eq | eq | eq
        · exact (zi (eq.symm ▸ pi.le)).elim
        · exact (zi (eq.symm ▸ qi.le)).elim
        · exact (noR (eq ▸ zy)).elim
      · rcases allMiddle ⟨zm, fun h => h.not_lt zy⟩ with eq | eq | eq
        · exact (zi eq.le).elim
        · exact eq ▸ zy
        · exact (noR (r_when_j (eq ▸ zy))).elim
    · refine ⟨?_, ky⟩
      obtain ⟨z, zy, zk⟩ := competing ky
      by_cases zm : IsMin z
      · rcases minList zm with eq | eq | eq
        · exact (zk (eq.symm ▸ pk.le)).elim
        · exact (zk (eq.symm ▸ qk.le)).elim
        · exact (noR (eq ▸ zy)).elim
      · rcases allMiddle ⟨zm, fun h => h.not_lt zy⟩ with eq | eq | eq
        · exact eq ▸ zy
        · exact (zk eq.le).elim
        · exact (noR (r_when_j (eq ▸ zy))).elim
  have separation_of_missingR {A B : C} (AM : IsMax A) (BM : IsMax B) (ne : A ≠ B)
      (smA : ∃ z, IsMiddle z ∧ z < A) (smB : ∃ z, IsMiddle z ∧ z < B) (noR : ¬ r < A)
      (hA : WithLowerSet.toLowerSet (d.toSource A) ∈ U)
      (hB : WithLowerSet.toLowerSet (d.toSource B) ∈ U) : ¬ IsCategoricalOpen U := by
    obtain ⟨iA, kA⟩ := bothIfNoR smA noR
    have noJ : ¬ j < A := fun jA => noR (r_when_j jA)
    have merge {m n : C} (mB : m < B) (nNotB : ¬ n < B) (mA : m < A)
        (pM : p ≤ m) (qM : q ≤ m) (classification : ∀ z, IsMiddle z → z = m ∨ z = n ∨ z = j) :
        ¬ IsCategoricalOpen U := by
      have greatest (z : C) (zA : z ≤ A) (zB : z ≤ B) : z ≤ m := by
        have zA' : z < A := lt_of_le_of_ne zA (fun eq => ne (le_antisymm (eq ▸ zB) (AM (eq ▸ zB))))
        have zB' : z < B := lt_of_le_of_ne zB (fun eq => ne (le_antisymm (BM (eq ▸ zA)) (eq ▸ zA)))
        by_cases zm : IsMin z
        · rcases minList zm with eq | eq | eq
          · exact eq.symm ▸ pM
          · exact eq.symm ▸ qM
          · exact (noR (eq ▸ zA')).elim
        · rcases classification z ⟨zm, fun h => h.not_lt zA'⟩ with eq | eq | eq
          · exact eq.le
          · exact (nNotB (eq ▸ zB')).elim
          · exact (noJ (eq ▸ zA')).elim
      have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair AM BM ne
        (contractible_pair_union_of_greatest_common_lower mA.le mB.le greatest)
      have nonzero : 0 < (maxima C).card := Finset.card_pos.mpr ⟨A,mem_maxima.mpr AM⟩
      exact (ordinary.2 _ (by omega) cover).elim
    by_cases iB : i < B
    · by_cases kB : k < B
      · have pCover : p ⋖ i := ⟨pi, fun z pz zi => by
          have zm : IsMiddle z := ⟨fun h => h.not_lt pz, fun h => h.not_lt zi⟩
          rcases allMiddle zm with eq | eq | eq
          · exact lt_irrefl _ (eq ▸ zi)
          · exact notKI (eq ▸ zi)
          · exact asymm ij (eq ▸ zi)⟩
        have ACover : i ⋖ A := ⟨iA, fun z iz zA => by
          have zm : IsMiddle z := ⟨fun h => h.not_lt iz, fun h => h.not_lt zA⟩
          rcases allMiddle zm with eq | eq | eq
          · exact lt_irrefl _ (eq ▸ iz)
          · exact notIK (eq ▸ iz)
          · exact noJ (eq ▸ zA)⟩
        exact d.not_categoricalOpen_free_triangle_octahedron weak pq ik ne pm AM
          pCover ACover pi pk qi qk iA iB kA kB hA hB
      · exact merge iB kB iA pi.le qi.le (fun _ zm => allMiddle zm)
    · have kB := (supportChoice smB).resolve_left iB
      exact merge kB iB kA pk.le qk.le (fun _ zm => by
        rcases allMiddle zm with eq | eq | eq
        · exact Or.inr (Or.inl eq)
        · exact Or.inl eq
        · exact Or.inr (Or.inr eq))
  by_cases someA : ∃ z, IsMiddle z ∧ z < a
  · by_cases someB : ∃ z, IsMiddle z ∧ z < b
    · by_cases ra : r < a
      · by_cases rb : r < b
        · have rp : r ≠ p := fun eq => rj (eq.symm ▸ (pi.trans ij).le)
          exact d.not_categoricalOpen_free_edge_rectangle weak rp ab rm am ra rb.le
            (pBelow someA).le (pBelow someB).le rFree ha hb
        · exact separation_of_missingR bm am ab.symm someB someA rb hb ha
      · exact separation_of_missingR am bm ab someA someB ra ha hb
    · exact two_maxima_separated_of_no_middle_below_one_three_minima d weak core noIsolated
        fewMinima ordinary bm am ab.symm (fun zm zb => someB ⟨_,zm,zb⟩) hb ha
  · exact two_maxima_separated_of_no_middle_below_one_three_minima d weak core noIsolated
      fewMinima ordinary am bm ab (fun zm za => someA ⟨_,zm,za⟩) ha hb

end FiniteTopology
