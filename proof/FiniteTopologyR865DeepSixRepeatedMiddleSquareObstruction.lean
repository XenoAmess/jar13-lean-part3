module

public import FiniteTopologyGreedyWeakCheck
public import FiniteTopologyR490FloorMaxima
import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology ContinuousMap ObstructionStructure

set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

theorem upper_contractible_of_order_retract {P Q : Type*}
    [PartialOrder P] [PartialOrder Q] (extend : Q →o P) (retract : P →o Q)
    (fixed : ∀ q : Q, retract (extend q) = q)
    (contractible : ContractibleSpace (WithUpperSet P)) :
    ContractibleSpace (WithUpperSet Q) := by
  obtain ⟨point,hom⟩ := (contractible_iff_id_nullhomotopic _).mp contractible
  let f := WithUpperSet.map extend
  let g := WithUpperSet.map retract
  have path := ((Homotopic.refl f).hcomp hom).hcomp (Homotopic.refl g)
  have ident : g.comp ((ContinuousMap.id _).comp f) = ContinuousMap.id (WithUpperSet Q) := by
    ext q
    exact WithUpperSet.ofUpperSet.injective (fixed q.ofUpperSet)
  rw [ident] at path
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨g point,path⟩

theorem eq_of_isolated_in_contractible_upper {Q : Type*} [PartialOrder Q]
    (contractible : ContractibleSpace (WithUpperSet Q)) (w : Q)
    (isolated : ∀ y, y ≤ w ∨ w ≤ y → y = w) (y : Q) :
    y = w := by
  letI := contractible
  let point : WithUpperSet Q := WithUpperSet.toUpperSet w
  let s : Set (WithUpperSet Q) := {point}
  have sOpen : IsOpen s := IsUpperSet.isOpen_iff_isUpperSet.mpr fun a b ab ha => by
    have h : a = point := ha
    subst a
    exact isolated b (Or.inr ab)
  have complementOpen : IsOpen sᶜ := IsUpperSet.isOpen_iff_isUpperSet.mpr fun a b ab ha hb => by
    have h : b = point := hb
    subst b
    exact ha (isolated a (Or.inl ab))
  have everything : s = Set.univ := IsClopen.eq_univ
    ⟨isOpen_compl_iff.mp complementOpen, sOpen⟩ ⟨point, rfl⟩
  have member : WithUpperSet.toUpperSet y ∈ s := everything.symm ▸ Set.mem_univ _
  exact member

def squareRows : Rows := [12,12,0,0]

theorem squareOrder : StrictOrder 4 squareRows := orderCheck_sound (by decide +kernel)

local instance : DecidableEq (CategoryOrder squareOrder) := inferInstanceAs (DecidableEq (Fin 4))

theorem square_order_iff (p q : CategoryOrder squareOrder) :
    p ≤ q ↔ p = q ∨ (p.val < 2 ∧ 2 ≤ q.val) := by
  have checked : ∀ i j : Fin 4, strict squareRows i.val j.val = true ↔ i.val < 2 ∧ 2 ≤ j.val := by
    decide +kernel
  exact or_congr Iff.rfl (checked (show Fin 4 from p) (show Fin 4 from q))

theorem square_not_contractible : ¬ ContractibleSpace (WithUpperSet (CategoryOrder squareOrder)) := by
  intro contraction
  let iso : CategoryOrder squareOrder ≃o {x : CategoryOrder squareOrder // x.val ∈ List.range 4} :=
    { toFun := fun x => ⟨x, List.mem_range.mpr x.isLt⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have active : ActiveContractible squareOrder (List.range 4) :=
    (upperSetHomeomorph iso).contractibleSpace_iff.mp contraction
  have verified := (greedyBeatContraction_iff (fuel := 4) squareOrder List.nodup_range
    (fun _ => List.mem_range.mp) (by decide)).mpr active
  exact (by decide +kernel : greedyBeatContraction squareRows 4 (List.range 4) ≠ true) verified

/-- The two levels of a height-one order map onto any embedded complete
two-by-two square by keeping its four vertices and folding the other points along levels. -/
theorem no_contractible_square_of_height_one {P : Type*} [PartialOrder P] {a b c d : P}
    (low : ∀ {x y : P}, x < y → IsMin x ∧ ¬ IsMin y)
    (ab : a ≠ b) (cd : c ≠ d)
    (ac : a < c) (ad : a < d) (bc : b < c) (bd : b < d)
    (contractible : ContractibleSpace (WithUpperSet P)) : False := by
  classical
  let Q := CategoryOrder squareOrder
  let squareEmbedding : Q →o P :=
    ⟨fun v => if v.val = 0 then a else if v.val = 1 then b else if v.val = 2 then c else d, by
      intro p q related
      rcases (square_order_iff p q).mp related with rfl | ⟨pv, qv⟩
      · exact le_rfl
      · have left : p.val = 0 ∨ p.val = 1 := by omega
        have right : q.val = 2 ∨ q.val = 3 := by
          have := q.isLt
          omega
        rcases left with p0 | p1 <;> rcases right with q2 | q3
        · simpa [p0, q2] using ac.le
        · simpa [p0, q3] using ad.le
        · simpa [p1, q2] using bc.le
        · simpa [p1, q3] using bd.le⟩
  let retract : P →o Q :=
    ⟨fun x => if IsMin x then (if x = b then (1 : Fin 4) else (0 : Fin 4))
      else if x = d then (3 : Fin 4) else (2 : Fin 4), by
      intro x y le
      by_cases same : x = y
      · subst y; exact le_rfl
      have ⟨xmin,yNotMin⟩ := low (lt_of_le_of_ne le same)
      apply (square_order_iff _ _).mpr
      apply Or.inr
      simp only [xmin, yNotMin, ite_true, ite_false]
      constructor
      · by_cases eq : x = b <;> simp [eq]
      · by_cases eq : y = d <;> simp [eq]⟩
  have minA : IsMin a := (low ac).1
  have minB : IsMin b := (low bc).1
  have notMinC : ¬ IsMin c := (low ac).2
  have notMinD : ¬ IsMin d := (low ad).2
  have fixed (q : Q) : retract (squareEmbedding q) = q := by
    change retract (squareEmbedding (show Fin 4 from q)) = q
    fin_cases q
    · change (if IsMin a then (if a=b then (1 : Fin 4) else 0) else if a=d then 3 else 2) = 0
      simp [minA, ab]
    · change (if IsMin b then (if b=b then (1 : Fin 4) else 0) else if b=d then 3 else 2) = 1
      simp [minB]
    · change (if IsMin c then (if c=b then (1 : Fin 4) else 0) else if c=d then 3 else 2) = 2
      simp [notMinC, cd]
    · change (if IsMin d then (if d=b then (1 : Fin 4) else 0) else if d=d then 3 else 2) = 3
      simp [notMinD]
  exact square_not_contractible (upper_contractible_of_order_retract squareEmbedding retract fixed contractible)

theorem upBeat_of_contractible_antichain_link {P : Type*} [PartialOrder P] (x : P)
    (antichain : ∀ a b : {p : P // x < p}, a ≤ b → a = b)
    (contractible : ContractibleSpace (WithUpperSet {p : P // x < p})) : UpBeat x := by
  obtain ⟨w, _⟩ := (contractible_iff_id_nullhomotopic _).mp contractible
  let point := w.ofUpperSet
  refine ⟨point.val, point.property, ?_⟩
  intro y xy
  let yy : {p : P // x < p} := ⟨y, xy⟩
  have same := eq_of_isolated_in_contractible_upper contractible point
    (fun other comparable => comparable.elim (antichain _ _) (fun le => (antichain _ _ le).symm)) yy
  exact (congrArg Subtype.val same).ge

theorem downBeat_of_contractible_antichain_link {P : Type*} [PartialOrder P] (x : P)
    (antichain : ∀ a b : {p : P // p < x}, a ≤ b → a = b)
    (contractible : ContractibleSpace (WithUpperSet {p : P // p < x})) : DownBeat x := by
  obtain ⟨w, _⟩ := (contractible_iff_id_nullhomotopic _).mp contractible
  let point := w.ofUpperSet
  refine ⟨point.val, point.property, ?_⟩
  intro y yx
  let yy : {p : P // p < x} := ⟨y, yx⟩
  have same := eq_of_isolated_in_contractible_upper contractible point
    (fun other comparable => comparable.elim (antichain _ _) (fun le => (antichain _ _ le).symm)) yy
  exact (congrArg Subtype.val same).le

#print axioms square_not_contractible
#print axioms no_contractible_square_of_height_one
#print axioms upBeat_of_contractible_antichain_link
#print axioms downBeat_of_contractible_antichain_link

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
