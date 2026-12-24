module

public import Batteries.Tactic.OpenPrivate
public import FiniteTopologyLSFirstSubdivisionChartEdgeBridge
public import FiniteTopologyLSWeakDeletionFirstMixedCocycleColouring
public import FiniteTopologyLSWidePackedColourTree
public import FiniteTopologyR865PackedCoordinateWitness
import all FiniteTopologyLSDiscreteMaxima
import all FiniteTopologyLSCupSquareSubdivision

@[expose] public section

namespace FiniteTopology.HomologyRowCertificate

open Topology Set CategoricalFence
open private categoricalOpen_pullback from FiniteTopologyLSDiscreteMaxima

inductive BaseCocycleCoordinateWitness (n s m : Nat) where
  | cocycle (payload : FirstCoverCocycleBlocker n)
  | coordinate (payload : PackedCoordinateWitness s m)

def BaseCocycleCoordinateWitness.anchors {n s m : Nat} :
    BaseCocycleCoordinateWitness n s m → List (Fin m)
  | .cocycle entry => (List.finRange m).filter (fun i => entry.support.testBit i.val)
  | .coordinate entry => entry.anchors

structure BaseCocycleCoordinateCertificate (n s m : Nat) where
  witnesses : Array (BaseCocycleCoordinateWitness n s m)
  tree : String

def baseWitnessCheck {n s : Nat} {r sd : Rows}
    (order : StrictOrder n r) (subdivided : StrictOrder s sd) (facets : List Nat)
    (anchor : Fin facets.length → Fin s) :
    BaseCocycleCoordinateWitness n s facets.length → Bool
  | .cocycle entry => entry.check order facets
  | .coordinate entry => entry.check subdivided anchor

def BaseCocycleCoordinateCertificate.check {n s : Nat} {r sd : Rows}
    (order : StrictOrder n r) (subdivided : StrictOrder s sd) (facets : List Nat)
    (anchor : Fin facets.length → Fin s)
    (certificate : BaseCocycleCoordinateCertificate n s facets.length) (wide : Bool) : Bool :=
  certificate.witnesses.toList.all (baseWitnessCheck order subdivided facets anchor) &&
    (let supports := certificate.witnesses.map BaseCocycleCoordinateWitness.anchors
     if wide then WideColourDecoder.packedColourTreeCheck supports certificate.tree
     else packedColourTreeCheck supports certificate.tree)

/-- The original order certifies cocycles while the subdivision certifies its coordinate traps. -/
theorem no_first_cover_of_base_cocycle_coordinate_certificate {n : Nat} {r sd : Rows}
    (order : StrictOrder n r) {faces : Faces} (faceList : faces = firstSubdivisionFaces n r)
    (incidence : checkSubdivisionRows faces sd = true)
    {facets : List Nat} (facetsOK : firstCoverFacetsCheck n r facets = true)
    (anchor : Fin facets.length → Fin faces.length)
    (anchored : ∀ i : Fin facets.length, faces[(anchor i).val] = facets[i.val])
    (certificate : BaseCocycleCoordinateCertificate n faces.length facets.length) (wide : Bool)
    (checked : certificate.check order (subdivisionStrictOrder order faceList incidence) facets anchor wide = true) :
    ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2 := by
  classical
  letI : PartialOrder (Fin n) := order.toPartialOrder
  let subdivided := subdivisionStrictOrder order faceList incidence
  let site (i : Fin facets.length) := firstCoverFacet order facetsOK i.isLt
  let iso := firstSubdivisionRowOrderIso order faceList incidence
  let home := lowerSetHomeomorph iso
  intro cover
  obtain ⟨chart,categorical,full⟩ := cover
  let colour (s : BarycentricSubdivision (Fin n)) : Fin 2 :=
    Classical.choose (full (WithLowerSet.toLowerSet s))
  have inChart (s : BarycentricSubdivision (Fin n)) :
      WithLowerSet.toLowerSet s ∈ chart (colour s) := Classical.choose_spec (full _)
  let encode (j : Fin 2) : Bool := j.val == 1
  let decode (paint : Bool) : Fin 2 := if paint then 1 else 0
  have inverse (j : Fin 2) : decode (encode j) = j := by fin_cases j <;> decide
  let paint (i : Fin facets.length) := encode (colour (site i))
  obtain ⟨witnesses,tree⟩ := Bool.and_eq_true_iff.mp checked
  have unavoidable :
      ∃ i : Nat, ∃ clause : List (Fin facets.length),
        (certificate.witnesses.map BaseCocycleCoordinateWitness.anchors)[i]? = some clause ∧
          ∃ side : Bool, ∀ j ∈ clause, paint j = side := by
    cases wide
    · exact packedColourTree_unavoidable tree paint
    · exact WideColourDecoder.packedColourTree_unavoidable tree paint
  obtain ⟨i,clause,found,side,mono⟩ := unavoidable
  rw [Array.getElem?_map] at found
  cases hit : certificate.witnesses[i]? with
  | none => simp [hit] at found
  | some witness =>
    have same : witness.anchors = clause := by simpa [hit] using found
    have listed : witness ∈ certificate.witnesses.toList :=
      Array.mem_def.mp (Array.mem_of_getElem? hit)
    have verified := List.all_eq_true.mp witnesses witness listed
    have chosen (a : Fin facets.length) (member : a ∈ witness.anchors) :
        colour (site a) = decode side := by
      simpa only [paint,inverse] using congrArg decode (mono a (same ▸ member))
    cases witness with
    | coordinate box =>
      have chartOpen := categoricalOpen_pullback home (categorical (decode side))
      apply box.denies subdivided anchor verified _ chartOpen
      intro a member
      have agree : iso (anchor a) = site a :=
        firstSubdivisionRowOrderIso_facet_of_mask order faceList incidence facetsOK (anchor a) a (anchored a)
      change WithLowerSet.toLowerSet (iso (anchor a)) ∈ chart (decode side)
      rw [agree, ← chosen a member]
      exact inChart (site a)
    | cocycle blocker =>
      have monoSites {j : Nat} (bound : j < facets.length) (active : blocker.support.testBit j = true) :
          colour (firstCoverFacet order facetsOK bound) = decode side :=
        chosen ⟨j,bound⟩ (List.mem_filter.mpr ⟨List.mem_finRange _,active⟩)
      cases blocker with
      | edge entry =>
        apply FirstCoverEdgeBlocker.obstructs_colour order facetsOK verified colour _ (decode side)
          (fun bound active => monoSites bound active)
        intro c
        choose potential exactOn using (fun j => c.exact_on_subdivision_chart (categorical j))
        exact ⟨potential,fun face {a b} ha hb ab => exactOn (colour face) (inChart face) ha hb ab.le⟩
      | triangle entry =>
        apply FirstCoverTriangleBlocker.obstructs_colour order facetsOK verified colour _ (decode side)
          (fun bound active => monoSites bound active)
        intro c
        choose potential exactOn using (fun j => c.exact_on_triangles_of_firstSubdivision_chart (categorical j))
        refine ⟨potential,fun face t ha hb hc => exactOn (colour face) t ?_⟩
        have stays : triangleFace t ≤ face := by
          cases t with
          | mk first middle last firstMiddle middleLast =>
            intro point belongs
            have members : point = first ∨ point = middle ∨ point = last := by
              simpa only [triangleFace,Finset.mem_insert,Finset.mem_singleton] using belongs
            rcases members with x | y | z
            · exact x.symm ▸ ha
            · exact y.symm ▸ hb
            · exact z.symm ▸ hc
        exact IsLowerSet.isOpen_iff_isLowerSet.mp (categorical (colour face)).1 stays (inChart face)

#print axioms no_first_cover_of_base_cocycle_coordinate_certificate
end FiniteTopology.HomologyRowCertificate
