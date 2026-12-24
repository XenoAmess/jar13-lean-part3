module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSMaximalPairCover
public import FiniteTopologyLSWeakDeletionHighTargetGreatestCommon
public import FiniteTopologyLSWeakDeletionHighTargetHexagon
public import FiniteTopologyLSWeakDeletionHighTargetIdenticalLower
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddle
public import FiniteTopologyLSWeakDeletionHighTargetOneMiddleThreeMinima
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyLSWeakDeletionHighTargetThreeMinimaTwoMiddle
public import FiniteTopologyObstructionStructure
public import FiniteTopologySharpRiseElementary
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

/-- With at most three minima and two middle points, a beat-free survivor
retract inherits the source ordinary categorical-cover bound. -/
theorem WeakDeletionOrderRetract.hasCategoricalOpenCover_of_three_minima_two_middle
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C]
    (diagram : WeakDeletionOrderRetract x C) (weak : IsWeakPoint x)
    (core : NoBeat C) (fewMinima : (minima C).card ≤ 3) (fewMiddle : (middle C).card ≤ 2)
    (noIsolated : ∀ y : C, ¬ (IsMin y ∧ IsMax y))
    {i j : C} (im : IsMiddle i) (jm : IsMiddle j) (ij : i ≠ j)
    {k : Nat} (cover : HasCategoricalOpenCover (WithLowerSet P) k) :
    HasCategoricalOpenCover (WithLowerSet C) k := by
  classical
  apply diagram.hasCategoricalOpenCover_of_maxima_transfer _ cover
  intro U categorical
  let inChart (y : C) := IsMax y ∧ WithLowerSet.toLowerSet (diagram.toSource y) ∈ U
  let none (y : C) := ¬ i < y ∧ ¬ j < y
  let both (y : C) := i < y ∧ j < y
  let sole (m y : C) := ∀ z < y, IsMiddle z → z = m
  let single (y : C) := ∃ m, IsMiddle m ∧ m < y ∧ sole m y
  have only {z : C} (zm : IsMiddle z) : z = i ∨ z = j :=
    allMiddleEq fewMiddle im jm zm ij
  have noTetra {p q r s : C} (pq : p < q) (qr : q < r) (rs : r < s) : False :=
    middle_incomparable_of_three_minima_two_middle core fewMinima fewMiddle
      ⟨fun m => m.not_lt pq, fun m => m.not_lt qr⟩
      ⟨fun m => m.not_lt qr, fun m => m.not_lt rs⟩ qr
  have lowerStr {a b y : C} (ha : inChart a) (hb : inChart b) (ab : a ≠ b)
      (ya : y ≤ a) (yb : y ≤ b) : y < a ∧ y < b := by
    have amB : ¬ a ≤ b := fun h => ab (le_antisymm h (ha.1 h))
    have bmA : ¬ b ≤ a := fun h => ab (le_antisymm (hb.1 h) h)
    exact ⟨lt_of_le_of_ne ya (fun h => amB (h ▸ yb)), lt_of_le_of_ne yb (fun h => bmA (h ▸ ya))⟩
  have freeNone {p y : C} (off : none y) (z : C) : ¬ (p < z ∧ z < y) := by
    rintro ⟨pz, zy⟩
    exact (only ⟨fun mn => mn.not_lt pz, fun mx => mx.not_lt zy⟩).elim
      (fun eq => off.1 (eq ▸ zy)) (fun eq => off.2 (eq ▸ zy))
  have freeSingle {m y r : C} (outside : ¬ r ≤ m) (all : sole m y)
      (z : C) : ¬ (r < z ∧ z < y) := by
    rintro ⟨rz, zy⟩
    have eq := all z zy ⟨fun mn => mn.not_lt rz, fun mx => mx.not_lt zy⟩
    exact outside (eq ▸ rz.le)
  have profile (y : C) : none y ∨ single y ∨ both y := by
    by_cases iy : i < y
    · by_cases jy : j < y
      · exact Or.inr (Or.inr ⟨iy, jy⟩)
      · exact Or.inr (Or.inl ⟨i, im, iy, fun z zy zm =>
          (only zm).resolve_right (fun eq => jy (eq ▸ zy))⟩)
    · by_cases jy : j < y
      · exact Or.inr (Or.inl ⟨j, jm, jy, fun z zy zm =>
          (only zm).resolve_left (fun eq => iy (eq ▸ zy))⟩)
      · exact Or.inl ⟨iy, jy⟩
  have minAbove {m y : C} (mm : IsMiddle m) (my : m < y)
      (all : sole m y) :
      (∃ r, IsMin r ∧ r < y ∧ ¬ r ≤ m) ∧ ∀ p, IsMin p → p < y := by
    obtain ⟨r, ry, gap⟩ : ∃ r : C, r < y ∧ ¬ r ≤ m := by
      by_contra! no
      exact (core y).2 ⟨m, my, no⟩
    have rm : IsMin r := Classical.byContradiction fun no =>
      gap (all r ry ⟨no, fun max => max.not_lt ry⟩).le
    obtain ⟨u, v, uv, um, vm, umid, vmid⟩ := exists_two_minima_below core mm.1
    refine ⟨⟨r, rm, ry, gap⟩, fun p pm => ?_⟩
    have ur : u ≠ r := fun eq => gap (eq ▸ umid.le)
    have vr : v ≠ r := fun eq => gap (eq ▸ vmid.le)
    rcases one_of_three_minima fewMinima um vm rm pm uv ur vr with rfl | rfl | rfl
    · exact umid.trans my
    · exact vmid.trans my
    · exact ry
  have noMidPair {a b : C} (ha : inChart a) (hb : inChart b) (ab : a ≠ b) (na : none a) :
      ∃ p, IsMin p ∧ p < a ∧ p < b ∧ ∀ z, z ≤ a → z ≤ b → z ≤ p := by
    obtain ⟨p, pm, pa, pb⟩ := common_minimum_of_at_most_three_minima core fewMinima
      (fun h => noIsolated a ⟨h, ha.1⟩) (fun h => noIsolated b ⟨h, hb.1⟩)
    refine ⟨p, pm, pa, pb, fun z za zb => ?_⟩
    by_cases same : z = p
    · exact same.le
    · exact (diagram.not_categoricalOpen_free_edge_rectangle weak (fun eq => same eq.symm) ab pm ha.1
        pa pb.le za zb (freeNone na) ha.2 hb.2 categorical).elim
  have noneVsAll {a b : C} (ha : inChart a) (hb : inChart b) (ab : a ≠ b) (na : none a)
      (allb : ∀ p, IsMin p → p < b) : False := by
    obtain ⟨p, q, pq, pm, qm, pa, qa⟩ :=
      exists_two_minima_below core (fun h => noIsolated a ⟨h, ha.1⟩)
    exact diagram.not_categoricalOpen_free_edge_rectangle weak pq ab pm ha.1
      pa (allb p pm).le qa.le (allb q qm).le (freeNone na) ha.2 hb.2 categorical
  have singleVsAll {a b : C} (ha : inChart a) (hb : inChart b) (ab : a ≠ b)
      (sa : single a) (allb : ∀ p, IsMin p → p < b) : False := by
    obtain ⟨m, mm, ma, onlyA⟩ := sa
    obtain ⟨r, rm, ra, outside⟩ := (minAbove mm ma onlyA).1
    obtain ⟨p, _, _, pm, _, pM, _⟩ := exists_two_minima_below core mm.1
    have rp : r ≠ p := fun eq => outside (eq.symm ▸ pM.le)
    exact diagram.not_categoricalOpen_free_edge_rectangle weak rp ab rm ha.1
      ra (allb r rm).le (pM.trans ma).le (allb p pm).le (freeSingle outside onlyA)
      ha.2 hb.2 categorical
  have singleForcesBoth {a b : C} (ha : inChart a) (hb : inChart b) (ab : a ≠ b)
      (sa : single a) : both b := by
    obtain ⟨m, mm, ma, onlyA⟩ := sa
    have allA := (minAbove mm ma onlyA).2
    rcases profile b with nb | ⟨z, zm, zb, onlyB⟩ | bothB
    · exact (noneVsAll hb ha ab.symm nb allA).elim
    · exact (singleVsAll hb ha ab.symm ⟨z, zm, zb, onlyB⟩ allA).elim
    · exact bothB
  have pairSingle {a b : C} (ha : inChart a) (hb : inChart b) (ab : a ≠ b)
      (sa : single a) :
      ∃ m, m < a ∧ m < b ∧ ∀ z, z ≤ a → z ≤ b → z ≤ m := by
    have bb := singleForcesBoth ha hb ab sa
    obtain ⟨m, mm, ma, onlyA⟩ := sa
    have mb : m < b := (only mm).elim (fun eq => eq.symm ▸ bb.1) (fun eq => eq.symm ▸ bb.2)
    refine ⟨m, ma, mb, fun z za zb => ?_⟩
    obtain ⟨za', zb'⟩ := lowerStr ha hb ab za zb
    by_cases zm : IsMin z
    · apply Classical.byContradiction
      intro outside
      obtain ⟨p, _, _, _, _, pM, _⟩ := exists_two_minima_below core mm.1
      have zp : z ≠ p := fun eq => outside (eq.symm ▸ pM.le)
      exact diagram.not_categoricalOpen_free_edge_rectangle weak zp ab zm ha.1
        za' zb (pM.trans ma).le (pM.trans mb).le (freeSingle outside onlyA)
        ha.2 hb.2 categorical
    · exact (onlyA z za' ⟨zm, fun max => max.not_lt za'⟩).le
  have doubleBoth {a b : C} (ha : inChart a) (hb : inChart b) (ab : a ≠ b)
      (ba : both a) (bb : both b) :
      ∃ p, IsMin p ∧ p < i ∧ p < j ∧
        (∀ q, IsMin q → q < i → q < j → q = p) ∧
        (∀ q, IsMin q → q < i ∨ q < j) := by
    obtain ⟨p, pm, pi, pj⟩ := common_minimum_of_at_most_three_minima core fewMinima im.1 jm.1
    have unique (q : C) (qm : IsMin q) (qi : q < i) (qj : q < j) : q = p := by
      apply Classical.byContradiction
      intro qp
      exact diagram.not_categoricalOpen_octahedron weak noTetra (fun eq => qp eq.symm) ij ab pi pj qi qj
        ba.1 bb.1 ba.2 bb.2 ha.2 hb.2 categorical
    have apart {z : C} (zm : IsMiddle z) : ∃ q, IsMin q ∧ q < z ∧ q ≠ p := by
      obtain ⟨q, r, qr, qm, rm, qz, rz⟩ := exists_two_minima_below core zm.1
      by_cases qp : q = p
      · exact ⟨r, rm, rz, fun rp => qr (qp.trans rp.symm)⟩
      · exact ⟨q, qm, qz, qp⟩
    obtain ⟨q, qm, qi, qp⟩ := apart im
    obtain ⟨r, rm, rj, rp⟩ := apart jm
    have qr : q ≠ r := fun eq => qp (unique q qm qi (eq.symm ▸ rj))
    refine ⟨p, pm, pi, pj, unique, fun z zm => ?_⟩
    rcases one_of_three_minima fewMinima pm qm rm zm qp.symm rp.symm qr with e | e | e
    · exact Or.inl (e.symm ▸ pi)
    · exact Or.inl (e.symm ▸ qi)
    · exact Or.inr (e.symm ▸ rj)
  by_cases double : ∃ a b, inChart a ∧ inChart b ∧ a ≠ b ∧ both a ∧ both b
  · obtain ⟨a, b, ha, hb, ab, ba, bb⟩ := double
    obtain ⟨p, pm, pi, pj, unique, support⟩ := doubleBoth ha hb ab ba bb
    let T : Set C := { y | inChart y }
    let L : Set C := { y | y ≤ a ∧ y ≤ b }
    have contract : ContractibleSpace (WithLowerSet L) :=
      contractible_common_of_two_middle_one_shared_minimum core fewMinima fewMiddle
        im jm ij ha.1 ab ba.1 bb.1 ba.2 bb.2 pm pi pj unique
    have allBelow {y : C} (byy : both y) (q : C) (qm : IsMin q) : q < y :=
      (support q qm).elim (fun qi => qi.trans byy.1) (fun qj => qj.trans byy.2)
    have allBoth {y : C} (hy : y ∈ T) : both y := by
      by_cases ya : y = a
      · exact ya.symm ▸ ba
      rcases profile y with ny | sy | byy
      · exact (noneVsAll hy ha ya ny (allBelow ba)).elim
      · exact (singleVsAll hy ha ya sy (allBelow ba)).elim
      · exact byy
    have shape (y : C) (hy : y ∈ T) (z : C) : z < y ↔ z ∈ L := by
      have yBoth := allBoth hy
      constructor
      · intro zy
        by_cases zm : IsMin z
        · exact ⟨(allBelow ba z zm).le, (allBelow bb z zm).le⟩
        · rcases only ⟨zm, fun max => max.not_lt zy⟩ with e | e
          · exact ⟨e.symm ▸ ba.1.le, e.symm ▸ bb.1.le⟩
          · exact ⟨e.symm ▸ ba.2.le, e.symm ▸ bb.2.le⟩
      · intro hz
        have za := (lowerStr ha hb ab hz.1 hz.2).1
        by_cases zm : IsMin z
        · exact allBelow yBoth z zm
        · rcases only ⟨zm, fun max => max.not_lt za⟩ with e | e
          · exact e.symm ▸ yBoth.1
          · exact e.symm ▸ yBoth.2
    let W : Set C := { y | y ∈ L ∨ y ∈ T }
    have lower : IsLowerSet W := by
      intro y z yz hz
      rcases hz with hL | hT
      · exact Or.inl ⟨yz.trans hL.1, yz.trans hL.2⟩
      · rcases lt_or_eq_of_le yz with lt | rfl
        · exact Or.inl ((shape y hT z).mp lt)
        · exact Or.inr hT
    have chart := categorical_lower_subtype_of_contractible W lower
      (contractible_union_of_identical_strict_lower (fun _ hy => hy.1) shape contract)
    exact ⟨_, chart, fun _ ym hy => Or.inr ⟨ym, hy⟩⟩
  · have pair {a b : C} (ha : inChart a) (hb : inChart b) (ab : a ≠ b) :
        ∃ p, p < a ∧ p < b ∧ ∀ z, z ≤ a → z ≤ b → z ≤ p := by
      rcases profile a with na | sa | ba
      · obtain ⟨p, _, pa, pb, common⟩ := noMidPair ha hb ab na
        exact ⟨p, pa, pb, common⟩
      · exact pairSingle ha hb ab sa
      rcases profile b with nb | sb | bb
      · obtain ⟨p, _, pb, pa, common⟩ := noMidPair hb ha ab.symm nb
        exact ⟨p, pa, pb, fun z za zb => common z zb za⟩
      · obtain ⟨p, pb, pa, common⟩ := pairSingle hb ha ab.symm sb
        exact ⟨p, pa, pb, fun z za zb => common z zb za⟩
      · exact (double ⟨a, b, ha, hb, ab, ba, bb⟩).elim
    have tripleNotSingle {a b c : C} (ha : inChart a) (hb : inChart b) (hc : inChart c)
        (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) : ¬ single a := by
      intro sa
      exact double ⟨b, c, hb, hc, bc, singleForcesBoth ha hb ab sa,
        singleForcesBoth ha hc ca.symm sa⟩
    have tripleWithNone {a b c : C} (ha : inChart a) (hb : inChart b) (hc : inChart c)
        (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (na : none a) : False := by
      obtain ⟨p, pm, pa, pb, pGreat⟩ := noMidPair ha hb ab na
      obtain ⟨r, rm, ra, rc, rg⟩ := noMidPair ha hc ca.symm na
      have rGreat (z : C) (zc : z ≤ c) (za : z ≤ a) : z ≤ r := rg z za zc
      have pairBC :
          ∃ q, IsMin q ∧ q < b ∧ q < c ∧ ∀ z, z ≤ b → z ≤ c → z ≤ q := by
        rcases profile b with nb | sb | bb
        · exact noMidPair hb hc bc nb
        · exact (tripleNotSingle hb hc ha bc ca ab sb).elim
        rcases profile c with nc | sc | cc
        · obtain ⟨q, qm, qc, qb, greatest⟩ := noMidPair hc hb bc.symm nc
          exact ⟨q, qm, qb, qc, fun z zb zc => greatest z zc zb⟩
        · exact (tripleNotSingle hc ha hb ca ab bc sc).elim
        · exact (double ⟨b, c, hb, hc, bc, bb, cc⟩).elim
      obtain ⟨q, qm, qb, qc, qGreat⟩ := pairBC
      have noCommon (z : C) (zm : IsMin z) (za : z < a) (zb : z < b) (zc : z < c) : False := by
        have findApart {y : C} (edge : z < y) : ∃ w, IsMin w ∧ w < y ∧ w ≠ z := by
          obtain ⟨i, j, different, im, jm, iy, jy⟩ :=
            exists_two_minima_below core (fun h => h.not_lt edge)
          by_cases eq : i = z
          · exact ⟨j, jm, jy, fun e => different (eq.trans e.symm)⟩
          · exact ⟨i, im, iy, eq⟩
        obtain ⟨u, um, ua, uz⟩ := findApart za
        obtain ⟨v, vm, vb, vz⟩ := findApart zb
        obtain ⟨w, wm, wc, wz⟩ := findApart zc
        have zp : z = p := le_antisymm (pGreat z za.le zb.le) (pm (pGreat z za.le zb.le))
        have zq : z = q := le_antisymm (qGreat z zb.le zc.le) (qm (qGreat z zb.le zc.le))
        have zr : z = r := le_antisymm (rGreat z zc.le za.le) (rm (rGreat z zc.le za.le))
        have uv : u ≠ v := fun eq =>
          have le : u ≤ z := zp.symm ▸ pGreat u ua.le (eq.symm ▸ vb.le)
          uz (le_antisymm le (zm le))
        have uw : u ≠ w := fun eq =>
          have le : u ≤ z := zr.symm ▸ rGreat u (eq.symm ▸ wc.le) ua.le
          uz (le_antisymm le (zm le))
        have vw : v ≠ w := fun eq =>
          have le : v ≤ z := zq.symm ▸ qGreat v vb.le (eq.symm ▸ wc.le)
          vz (le_antisymm le (zm le))
        rcases one_of_three_minima fewMinima zm um vm wm uz.symm vz.symm uv with e | e | e
        · exact wz e
        · exact uw e.symm
        · exact vw e.symm
      have pq : p ≠ q := fun e => noCommon p pm pa pb (e.symm ▸ qc)
      have pr : p ≠ r := fun e => noCommon p pm pa pb (e.symm ▸ rc)
      exact diagram.not_categoricalOpen_free_edge_hexagon weak pq pr ab pm ha.1
        pa pb.le qb.le qc.le rc.le ra.le (freeNone na)
        ha.2 hb.2 hc.2 categorical
    have noTriple {a b c : C} (ha : inChart a) (hb : inChart b) (hc : inChart c)
        (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) : False := by
      rcases profile a with na | sa | ba
      · exact tripleWithNone ha hb hc ab bc ca na
      · exact tripleNotSingle ha hb hc ab bc ca sa
      rcases profile b with nb | sb | bb
      · exact tripleWithNone hb hc ha bc ca ab nb
      · exact tripleNotSingle hb hc ha bc ca ab sb
      · exact double ⟨a, b, ha, hb, ab, ba, bb⟩
    by_cases pairPresent : ∃ a b, inChart a ∧ inChart b ∧ a ≠ b
    · obtain ⟨a, b, ha, hb, ab⟩ := pairPresent
      obtain ⟨center, ca, cb, greatest⟩ := pair ha hb ab
      let W : Set C := {z | z ≤ a ∨ z ≤ b}
      have lower : IsLowerSet W := fun _ _ le mem => mem.imp le.trans le.trans
      have chart := categorical_lower_subtype_of_contractible W lower
        (contractible_pair_union_of_greatest_common_lower ca.le cb.le greatest)
      refine ⟨_, chart, fun y ym hy => ?_⟩
      change y ≤ a ∨ y ≤ b
      by_cases ya : y = a
      · exact Or.inl ya.le
      by_cases yb : y = b
      · exact Or.inr yb.le
      exact (noTriple ha hb ⟨ym, hy⟩ ab (fun eq => yb eq.symm) ya).elim
    · by_cases present : ∃ a, inChart a
      · obtain ⟨a, ha⟩ := present
        refine ⟨_, DiscreteMaxima.principal_lower_categorical (WithLowerSet.toLowerSet a), fun y ym hy => ?_⟩
        have ya : y = a := Classical.byContradiction fun diff => pairPresent ⟨y, a, ⟨ym, hy⟩, ha, diff⟩
        exact ya.le
      · exact ⟨_, DiscreteMaxima.principal_lower_categorical (WithLowerSet.toLowerSet i),
          fun y ym hy => (present ⟨y, ym, hy⟩).elim⟩

end FiniteTopology
