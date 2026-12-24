module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetCommonContractible
public import FiniteTopologyLSWeakDeletionHighTargetFourMiddleObstructions
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddle
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleThreeMinima
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddleLambda
public import FiniteTopologyLSWeakDeletionHighTargetTwoSharedMiddleContract
public import FiniteTopologyObstructionStructure
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

set_option maxHeartbeats 1000000 in
theorem two_maxima_separated_of_weakDeletion_three_middle_edge
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ z : C, ¬ (IsMin z ∧ IsMax z))
    (fewMinima : (minima C).card ≤ 3)
    {i j k : C} (im : IsMiddle i) (jm : IsMiddle j) (km : IsMiddle k)
    (ij : i < j) (ik : i ≠ k) (jk : j ≠ k)
    (allMiddle : ∀ ⦃z : C⦄, IsMiddle z → z = i ∨ z = j ∨ z = k)
    (midLt : ∀ ⦃p q : C⦄, IsMiddle p → IsMiddle q → p < q → p = i ∧ q = j)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  have competing {a b : C} (ab : a < b) : ∃ c : C, c < b ∧ ¬ c ≤ a := by
    by_contra! greatest
    exact (core b).2 ⟨a, ab, greatest⟩
  have strictCommon {A B z : C} (AM : IsMax A) (BM : IsMax B) (ne : A ≠ B)
      (zA : z ≤ A) (zB : z ≤ B) : z < A ∧ z < B :=
    ⟨lt_of_le_of_ne zA (fun eq => ne (le_antisymm (eq ▸ zB) (AM (eq ▸ zB)))),
      lt_of_le_of_ne zB (fun eq => ne (le_antisymm (BM (eq ▸ zA)) (eq ▸ zA)))⟩
  have incompatible_merge {A B : C} (AM : IsMax A) (BM : IsMax B) (ne : A ≠ B)
      (merge : ContractibleSpace (WithLowerSet {z : C // z ≤ A ∨ z ≤ B})) : False := by
    have cover := hasCategoricalOpenCover_one_fewer_than_maxima_of_pair AM BM ne merge
    have positive : 0 < (maxima C).card := Finset.card_pos.mpr ⟨A, mem_maxima.mpr AM⟩
    exact ordinary.2 _ (by omega) cover
  have allMinJ {z : C} (zm : IsMin z) : z < j := by
    obtain ⟨p,q,pq,pm,qm,pi,qi⟩ := exists_two_minima_below core im.1
    obtain ⟨r,rj,ri⟩ := competing ij
    have rm : IsMin r := by
      by_contra nonmin
      exact ri (midLt ⟨nonmin, fun h => h.not_lt rj⟩ jm rj).1.le
    rcases one_of_three_minima fewMinima pm qm rm zm pq (fun h => ri (h ▸ pi.le))
      (fun h => ri (h ▸ qi.le)) with zp | zq | zr
    · exact zp.symm ▸ pi.trans ij
    · exact zq.symm ▸ qi.trans ij
    · exact zr.symm ▸ rj
  have forceK {y : C} (jy : j < y) : k < y := by
    obtain ⟨z, zy, zj⟩ := competing jy
    have zm : IsMiddle z := ⟨fun m => zj (allMinJ m).le, fun h => h.not_lt zy⟩
    rcases allMiddle zm with eq | eq | eq
    · exact (zj (eq.symm ▸ ij.le)).elim
    · exact (zj eq.le).elim
    · exact eq ▸ zy
  have lowTipPair {A B : C} (AM : IsMax A) (BM : IsMax B) (ne : A ≠ B)
      (noJ : ¬ j < A) (iA : i < A) (iB : i < B) (kA : k < A) (kB : k < B)
      (hA : WithLowerSet.toLowerSet (d.toSource A) ∈ U)
      (hB : WithLowerSet.toLowerSet (d.toSource B) ∈ U) : ¬ IsCategoricalOpen U := by
    obtain ⟨p,pm,pi,pk⟩ := common_minimum_of_at_most_three_minima core fewMinima im.1 km.1
    by_cases another : ∃ q, IsMin q ∧ q < i ∧ q < k ∧ q ≠ p
    · obtain ⟨q,qm,qi,qk,qp⟩ := another
      have piCover : p ⋖ i := ⟨pi,fun z pz zi => by
        have zm : IsMiddle z := ⟨fun h => h.not_lt pz, fun h => h.not_lt zi⟩
        exact ij.ne ((midLt zm im zi).2)⟩
      have iACover : i ⋖ A := ⟨iA, fun z iz zA => by
        have zm : IsMiddle z := ⟨fun h => h.not_lt iz, fun h => h.not_lt zA⟩
        exact noJ ((midLt im zm iz).2 ▸ zA)⟩
      exact d.not_categoricalOpen_free_triangle_octahedron weak qp.symm ik ne pm AM
        piCover iACover pi pk qi qk iA iB kA kB hA hB
    · have unique (z : C) (zm : IsMin z) (zi : z < i) (zk : z < k) : z = p :=
        Classical.byContradiction fun ne => another ⟨z,zm,zi,zk,ne⟩
      have only (z : C) (zm : IsMiddle z) (zA : z ≤ A) (zB : z ≤ B) : z = i ∨ z = k := by
        rcases allMiddle zm with eq | eq | eq
        · exact Or.inl eq
        · exact (noJ (eq ▸ (strictCommon AM BM ne zA zB).1)).elim
        · exact Or.inr eq
      have common := contractible_common_of_two_shared_middle_one_shared_minimum
        core fewMinima im km only AM ne iA iB kA kB pm pi pk unique
      exact (incompatible_merge AM BM ne
        (contractible_pair_union_of_contractible_common_lower common)).elim
  have upperTipPair {A B : C} (AM : IsMax A) (ne : A ≠ B) (jA : j < A) (jB : j < B)
      (hA : WithLowerSet.toLowerSet (d.toSource A) ∈ U)
      (hB : WithLowerSet.toLowerSet (d.toSource B) ∈ U) : ¬ IsCategoricalOpen U := by
    have kA := forceK jA
    have kB := forceK jB
    obtain ⟨p,q,pq,pm,qm,pk,qk⟩ := exists_two_minima_below core km.1
    have pCover : p ⋖ k := ⟨pk, fun z pz zk => by
      have zm : IsMiddle z := ⟨fun h => h.not_lt pz,fun h => h.not_lt zk⟩
      exact jk ((midLt zm km zk).2).symm⟩
    have kCover : k ⋖ A := ⟨kA, fun z kz zA => by
      have zm : IsMiddle z := ⟨fun h => h.not_lt kz, fun h => h.not_lt zA⟩
      exact ik ((midLt km zm kz).1).symm⟩
    exact d.not_categoricalOpen_free_triangle_octahedron weak pq jk.symm ne pm AM
      pCover kCover pk (allMinJ pm) qk (allMinJ qm) kA kB jA jB hA hB
  have singletonPair {A B m : C} (AM : IsMax A) (BM : IsMax B) (ne : A ≠ B)
      (mm : IsMiddle m) (mA : m < A) (mB : m < B)
      (solo : ∀ {z : C}, IsMiddle z → z < A → z = m)
      (hA : WithLowerSet.toLowerSet (d.toSource A) ∈ U)
      (hB : WithLowerSet.toLowerSet (d.toSource B) ∈ U) : ¬ IsCategoricalOpen U := by
    have outsider : ∃ p, IsMin p ∧ p < A ∧ p < B ∧ ¬ p ≤ m := by
      apply Classical.byContradiction
      intro no
      have greatest (z : C) (zA : z ≤ A) (zB : z ≤ B) : z ≤ m := by
        obtain ⟨za,zb⟩ := strictCommon AM BM ne zA zB
        by_cases zm : IsMin z
        · exact Classical.byContradiction fun gap => no ⟨z,zm,za,zb,gap⟩
        · exact (solo ⟨zm,fun h => h.not_lt za⟩ za).le
      exact incompatible_merge AM BM ne
        (contractible_pair_union_of_greatest_common_lower mA.le mB.le greatest)
    obtain ⟨p,pm,pA,pB,pM⟩ := outsider
    obtain ⟨q,_,_,_,_,qm,_⟩ := exists_two_minima_below core mm.1
    have pq : p ≠ q := fun eq => pM (eq.symm ▸ qm.le)
    have free (z : C) : ¬ (p < z ∧ z < A) := by
      rintro ⟨pz,zA⟩
      exact pM (solo ⟨fun h => h.not_lt pz,fun h => h.not_lt zA⟩ zA ▸ pz.le)
    exact d.not_categoricalOpen_free_edge_rectangle weak pq ne pm AM
      pA pB.le (qm.trans mA).le (qm.trans mB).le free hA hB
  have singletonMinima {A m : C} (mm : IsMiddle m) (mA : m < A)
      (solo : ∀ {z : C}, IsMiddle z → z < A → z = m) :
      ∃ p, IsMin p ∧ p < A ∧ ¬ p ≤ m ∧ ∀ {z}, IsMin z → z < A := by
    obtain ⟨p,pA,pM⟩ := competing mA
    have pm : IsMin p := Classical.byContradiction fun notMin =>
      pM (solo ⟨notMin,fun h => h.not_lt pA⟩ pA).le
    refine ⟨p,pm,pA,pM,?_⟩
    intro z zm
    obtain ⟨q,r,qr,qm,rm,qM,rM⟩ := exists_two_minima_below core mm.1
    rcases one_of_three_minima fewMinima pm qm rm zm
      (fun eq => pM (eq.symm ▸ qM.le)) (fun eq => pM (eq.symm ▸ rM.le)) qr with eq | eq | eq
    · exact eq.symm ▸ pA
    · exact eq.symm ▸ qM.trans mA
    · exact eq.symm ▸ rM.trans mA
  have distinctSingletons {A B m n : C} (AM : IsMax A) (ne : A ≠ B) (mm : IsMiddle m) (nm : IsMiddle n)
      (mA : m < A) (nB : n < B)
      (soloA : ∀ {z : C}, IsMiddle z → z < A → z = m)
      (soloB : ∀ {z : C}, IsMiddle z → z < B → z = n)
      (hA : WithLowerSet.toLowerSet (d.toSource A) ∈ U)
      (hB : WithLowerSet.toLowerSet (d.toSource B) ∈ U) : ¬ IsCategoricalOpen U := by
    obtain ⟨p,pm,pA,pM,_⟩ := singletonMinima mm mA soloA
    obtain ⟨_,_,_,_,belowB⟩ := singletonMinima nm nB soloB
    obtain ⟨q,_,_,qm,_,qM,_⟩ := exists_two_minima_below core mm.1
    have pq : p ≠ q := fun eq => pM (eq.symm ▸ qM.le)
    have free (z : C) : ¬ (p < z ∧ z < A) := by
      rintro ⟨pz,zA⟩
      exact pM (soloA ⟨fun h => h.not_lt pz,fun h => h.not_lt zA⟩ zA ▸ pz.le)
    exact d.not_categoricalOpen_free_edge_rectangle weak pq ne pm AM
      pA (belowB pm).le (qM.trans mA).le (belowB qm).le free hA hB
  have onlyI {A : C} (noJ : ¬ j < A) (noK : ¬ k < A)
      {z : C} (zm : IsMiddle z) (zA : z < A) : z = i := by
    rcases allMiddle zm with eq | eq | eq
    · exact eq
    · exact (noJ (eq ▸ zA)).elim
    · exact (noK (eq ▸ zA)).elim
  have onlyK {A : C} (noI : ¬ i < A) {z : C} (zm : IsMiddle z) (zA : z < A) : z = k := by
    rcases allMiddle zm with eq | eq | eq
    · exact (noI (eq ▸ zA)).elim
    · exact (noI (ij.trans (eq ▸ zA))).elim
    · exact eq
  have noMid {A : C} (noI : ¬ i < A) (noK : ¬ k < A) :
      ∀ {z : C}, IsMiddle z → ¬ z < A :=
    fun zm zA => noK (onlyK noI zm zA ▸ zA)
  have lowFirst {A B : C} (AM : IsMax A) (BM : IsMax B) (ne : A ≠ B) (noJA : ¬ j < A)
      (hA : WithLowerSet.toLowerSet (d.toSource A) ∈ U)
      (hB : WithLowerSet.toLowerSet (d.toSource B) ∈ U) : ¬ IsCategoricalOpen U := by
    by_cases iA : i < A
    · by_cases kA : k < A
      · by_cases iB : i < B
        · by_cases kB : k < B
          · exact lowTipPair AM BM ne noJA iA iB kA kB hA hB
          · have noJB : ¬ j < B := fun jb => kB (forceK jb)
            exact singletonPair BM AM ne.symm im iB iA (onlyI noJB kB) hB hA
        · by_cases kB : k < B
          · exact singletonPair BM AM ne.symm km kB kA (onlyK iB) hB hA
          · exact two_maxima_separated_of_no_middle_below_one_three_minima d weak core
              noIsolated fewMinima ordinary BM AM ne.symm (noMid iB kB) hB hA
      · by_cases iB : i < B
        · exact singletonPair AM BM ne im iA iB (onlyI noJA kA) hA hB
        · by_cases kB : k < B
          · exact distinctSingletons AM ne im km iA kB (onlyI noJA kA) (onlyK iB) hA hB
          · exact two_maxima_separated_of_no_middle_below_one_three_minima d weak core
              noIsolated fewMinima ordinary BM AM ne.symm (noMid iB kB) hB hA
    · by_cases kA : k < A
      · by_cases kB : k < B
        · exact singletonPair AM BM ne km kA kB (onlyK iA) hA hB
        · by_cases iB : i < B
          · have noJB : ¬ j < B := fun jb => kB (forceK jb)
            exact distinctSingletons AM ne km im kA iB (onlyK iA) (onlyI noJB kB) hA hB
          · exact two_maxima_separated_of_no_middle_below_one_three_minima d weak core
              noIsolated fewMinima ordinary BM AM ne.symm (noMid iB kB) hB hA
      · exact two_maxima_separated_of_no_middle_below_one_three_minima d weak core
          noIsolated fewMinima ordinary AM BM ne (noMid iA kA) hA hB
  by_cases ja : j < a
  · by_cases jb : j < b
    · exact upperTipPair am ab ja jb ha hb
    · exact lowFirst bm am ab.symm jb hb ha
  · exact lowFirst am bm ab ja ha hb

end FiniteTopology
