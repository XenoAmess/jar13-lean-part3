module

public import FiniteTopologyLSMarkedThirteenOneSideFiveSixPositive

@[expose] public section

/-! Evaluate the subdivision matrix by traversing the face lists directly. -/

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath

def checkSubdivisionRowsByFace (faces : Faces) (rows : Rows) : Bool :=
  let indexed := faces.zipIdx
  indexed.all fun (a,i) =>
    let mask := rows[i]?.getD 0
    indexed.all fun (b,j) => mask.testBit j == (a != b && faceSubset a b)

theorem checkSubdivisionRowsByFace_sound {faces : Faces} {rows : Rows}
    (checked : checkSubdivisionRowsByFace faces rows = true) :
    checkSubdivisionRows faces rows = true := by
  have present (i : Fin faces.length) : (faces.get i,i.val) ∈ faces.zipIdx := by
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  have row := List.all_eq_true.mp checked (faces.get i,i.val) (present i)
  have entry := List.all_eq_true.mp row (faces.get j,j.val) (present j)
  exact entry

def compactEndpointCheck (n : Nat) (r : Rows) (e : ExplicitEndpointEvidence) : Bool :=
  (2 < e.ordinary) && (e.charts.length == e.ordinary) && checkCategoricalPieces n r e.charts &&
    OrdinaryTwoObstructionChart.checkCoverObstruction n r (e.ordinary-1) e.traps &&
    (e.faces == firstSubdivisionFaces n r) && checkSubdivisionRowsByFace e.faces e.comparisons &&
    checkFirstSubdivisionBeatCover e.faces e.comparisons e.left e.right

theorem compactEndpointCheck_sound {n : Nat} {r : Rows} {e : ExplicitEndpointEvidence}
    (checked : compactEndpointCheck n r e = true) : e.check n r = true := by
  obtain ⟨⟨⟨⟨⟨⟨big,size⟩,pieces⟩,traps⟩,faces⟩,matrix⟩,cover⟩ := by
    simpa only [compactEndpointCheck,Bool.and_eq_true] using checked
  simp only [ExplicitEndpointEvidence.check,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨big,size⟩,pieces⟩,traps⟩,faces⟩,
    checkSubdivisionRowsByFace_sound matrix⟩,cover⟩

def compactSourceCheck (n : Nat) (r : Rows) (trace : List Nat)
    (evidence : ExplicitEndpointEvidence) (obstruction : Option HomologyObstruction) : Bool :=
  match reduceRows n r trace with
  | none => false
  | some (coreSize,coreRows) =>
    (0 < coreSize) && (evidence.ordinary == 3) && compactEndpointCheck coreSize coreRows evidence &&
      obstructionCheck coreSize coreRows obstruction

theorem compactSourceCheck_sound {n : Nat} {r : Rows} {trace : List Nat}
    {evidence : ExplicitEndpointEvidence} {obstruction : Option HomologyObstruction}
    (checked : compactSourceCheck n r trace evidence obstruction = true) :
    sourceCertificateCheck n r trace evidence obstruction = true := by
  cases reduced : reduceRows n r trace with
  | none => simp [compactSourceCheck,reduced] at checked
  | some data =>
    obtain ⟨coreSize,coreRows⟩ := data
    obtain ⟨⟨⟨pos,three⟩,explicit⟩,homology⟩ := by
      simpa only [compactSourceCheck,reduced,Bool.and_eq_true] using checked
    simp only [sourceCertificateCheck,reduced,Bool.and_eq_true]
    exact ⟨⟨⟨pos,three⟩,compactEndpointCheck_sound explicit⟩,homology⟩

def PositiveAttachment.compactCheck (e : PositiveAttachment) : Bool :=
  let target := deletionRows e.rows (6 : Fin 13)
  orderCheck 13 e.rows && rowConnectivityCheck 13 e.rows &&
    greedyWeakCheck e.rows (List.range 13) 6 &&
    compactSourceCheck 13 e.rows e.sourceReduction e.source e.nontrivialSource &&
    (e.target.length == 2) && checkCategoricalPieces 12 target e.target &&
    obstructionCheck 12 target e.nontrivialTarget

theorem PositiveAttachment.compactCheck_sound {e : PositiveAttachment}
    (checked : e.compactCheck = true) : e.check = true := by
  obtain ⟨⟨⟨⟨⟨⟨lawful,connected⟩,weak⟩,source⟩,number⟩,target⟩,homology⟩ := by
    simpa only [PositiveAttachment.compactCheck,Bool.and_eq_true] using checked
  simp only [PositiveAttachment.check,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨lawful,connected⟩,weak⟩,compactSourceCheck_sound source⟩,number⟩,target⟩,homology⟩

#print axioms checkSubdivisionRowsByFace_sound
#print axioms compactEndpointCheck_sound
#print axioms PositiveAttachment.compactCheck_sound

end FiniteTopology.MarkedOrder.ThirteenOneSide
