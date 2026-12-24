module

public import FiniteTopologyR865OrdinaryFour245Relabeling

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hints_p2x03y03 : PackedRelabelIndex :=
  .node 2198667263 ⟨222, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 2198618111 ⟨221, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.node 2198863871 ⟨223, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))

theorem verified_p2x03y03 : (pilotCapsFrom (pilotTypes 2) 3 3).all
    (fun suffix => pilotRelabelMatches hints_p2x03y03 2 (3 :: 3 :: suffix)) = true := by
  decide +kernel

def hints_p2x03y15 : PackedRelabelIndex :=
  .node 2202009599 ⟨225, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 2201812991 ⟨224, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.empty)

theorem verified_p2x03y15 : (pilotCapsFrom (pilotTypes 2) 3 15).all
    (fun suffix => pilotRelabelMatches hints_p2x03y15 2 (3 :: 15 :: suffix)) = true := by
  decide +kernel

def hints_p2x03y63 : PackedRelabelIndex :=
  .node 2214592511 ⟨226, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.empty)
  (.empty)

theorem verified_p2x03y63 : (pilotCapsFrom (pilotTypes 2) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p2x03y63 2 (3 :: 63 :: suffix)) = true := by
  decide +kernel

def hints_p2x15y15 : PackedRelabelIndex :=
  .node 2403336191 ⟨228, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 2403139583 ⟨227, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.empty)

theorem verified_p2x15y15 : (pilotCapsFrom (pilotTypes 2) 3 15).all
    (fun suffix => pilotRelabelMatches hints_p2x15y15 2 (15 :: 15 :: suffix)) = true := by
  decide +kernel

def hints_p2x15y63 : PackedRelabelIndex :=
  .node 2415919103 ⟨229, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.empty)
  (.empty)

theorem verified_p2x15y63 : (pilotCapsFrom (pilotTypes 2) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p2x15y63 2 (15 :: 63 :: suffix)) = true := by
  decide +kernel

def hints_p2x63y63 : PackedRelabelIndex :=
  .node 3221225471 ⟨230, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.empty)
  (.empty)

theorem verified_p2x63y63 : (pilotCapsFrom (pilotTypes 2) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p2x63y63 2 (63 :: 63 :: suffix)) = true := by
  decide +kernel

def hints_p1x03y03 : PackedRelabelIndex :=
  .node 1125056511 ⟨192, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 1124925439 ⟨191, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.empty)

theorem verified_p1x03y03 : (pilotCapsFrom (pilotTypes 1) 3 3).all
    (fun suffix => pilotRelabelMatches hints_p1x03y03 1 (3 :: 3 :: suffix)) = true := by
  decide +kernel

def hints_p1x03y15 : PackedRelabelIndex :=
  .node 1128185855 ⟨194, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 1128169471 ⟨194, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.node 1128071167 ⟨193, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.empty))
  (.node 1128267775 ⟨196, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.node 1128202239 ⟨195, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.empty))

theorem verified_p1x03y15 : (pilotCapsFrom (pilotTypes 1) 3 15).all
    (fun suffix => pilotRelabelMatches hints_p1x03y15 1 (3 :: 15 :: suffix)) = true := by
  decide +kernel

def hints_p1x03y39 : PackedRelabelIndex :=
  .node 1134493695 ⟨198, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 1134477311 ⟨197, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.empty)

theorem verified_p1x03y39 : (pilotCapsFrom (pilotTypes 1) 3 39).all
    (fun suffix => pilotRelabelMatches hints_p1x03y39 1 (3 :: 39 :: suffix)) = true := by
  decide +kernel

def hints_p1x03y43 : PackedRelabelIndex :=
  .node 1135542271 ⟨198, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.empty)
  (.empty)

theorem verified_p1x03y43 : (pilotCapsFrom (pilotTypes 1) 3 43).all
    (fun suffix => pilotRelabelMatches hints_p1x03y43 1 (3 :: 43 :: suffix)) = true := by
  decide +kernel

def hints_p1x03y47 : PackedRelabelIndex :=
  .node 1136656383 ⟨200, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 1136590847 ⟨199, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.empty)

theorem verified_p1x03y47 : (pilotCapsFrom (pilotTypes 1) 3 47).all
    (fun suffix => pilotRelabelMatches hints_p1x03y47 1 (3 :: 47 :: suffix)) = true := by
  decide +kernel

def hints_p1x03y63 : PackedRelabelIndex :=
  .empty

theorem verified_p1x03y63 : (pilotCapsFrom (pilotTypes 1) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p1x03y63 1 (3 :: 63 :: suffix)) = true := by
  decide +kernel

def hints_p1x15y15 : PackedRelabelIndex :=
  .node 1329512447 ⟨202, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 1329496063 ⟨202, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.node 1329397759 ⟨201, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.empty))
  (.node 1329594367 ⟨204, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.node 1329528831 ⟨203, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.empty))

theorem verified_p1x15y15 : (pilotCapsFrom (pilotTypes 1) 3 15).all
    (fun suffix => pilotRelabelMatches hints_p1x15y15 1 (15 :: 15 :: suffix)) = true := by
  decide +kernel

def hints_p1x15y39 : PackedRelabelIndex :=
  .node 1335820287 ⟨207, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 1335803903 ⟨206, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.node 1335787519 ⟨205, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.empty))
  (.node 1335885823 ⟨208, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))

theorem verified_p1x15y39 : (pilotCapsFrom (pilotTypes 1) 3 39).all
    (fun suffix => pilotRelabelMatches hints_p1x15y39 1 (15 :: 39 :: suffix)) = true := by
  decide +kernel

def hints_p1x15y43 : PackedRelabelIndex :=
  .node 1336868863 ⟨207, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 1336852479 ⟨205, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.node 1336934399 ⟨208, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))

theorem verified_p1x15y43 : (pilotCapsFrom (pilotTypes 1) 3 43).all
    (fun suffix => pilotRelabelMatches hints_p1x15y43 1 (15 :: 43 :: suffix)) = true := by
  decide +kernel

def hints_p1x15y47 : PackedRelabelIndex :=
  .node 1337982975 ⟨210, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 1337917439 ⟨209, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.empty)

theorem verified_p1x15y47 : (pilotCapsFrom (pilotTypes 1) 3 47).all
    (fun suffix => pilotRelabelMatches hints_p1x15y47 1 (15 :: 47 :: suffix)) = true := by
  decide +kernel

def hints_p1x15y63 : PackedRelabelIndex :=
  .node 1342177279 ⟨211, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.empty)
  (.empty)

theorem verified_p1x15y63 : (pilotCapsFrom (pilotTypes 1) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p1x15y63 1 (15 :: 63 :: suffix)) = true := by
  decide +kernel

def hints_p1x39y39 : PackedRelabelIndex :=
  .node 1738473471 ⟨213, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 1738457087 ⟨212, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.empty)

theorem verified_p1x39y39 : (pilotCapsFrom (pilotTypes 1) 3 39).all
    (fun suffix => pilotRelabelMatches hints_p1x39y39 1 (39 :: 39 :: suffix)) = true := by
  decide +kernel

def hints_p1x39y43 : PackedRelabelIndex :=
  .node 1739522047 ⟨214, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 1739505663 ⟨212, #[0, 1, 3, 2, 4, 5, 8, 6, 7, 9, 10]⟩
    (.empty)
    (.empty))
  (.node 1739587583 ⟨215, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))

theorem verified_p1x39y43 : (pilotCapsFrom (pilotTypes 1) 3 43).all
    (fun suffix => pilotRelabelMatches hints_p1x39y43 1 (39 :: 43 :: suffix)) = true := by
  decide +kernel

def hints_p1x39y47 : PackedRelabelIndex :=
  .node 1740636159 ⟨217, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 1740570623 ⟨216, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.empty)

theorem verified_p1x39y47 : (pilotCapsFrom (pilotTypes 1) 3 47).all
    (fun suffix => pilotRelabelMatches hints_p1x39y47 1 (39 :: 47 :: suffix)) = true := by
  decide +kernel

def hints_p1x39y63 : PackedRelabelIndex :=
  .empty

theorem verified_p1x39y63 : (pilotCapsFrom (pilotTypes 1) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p1x39y63 1 (39 :: 63 :: suffix)) = true := by
  decide +kernel

def hints_p1x43y43 : PackedRelabelIndex :=
  .node 1806630911 ⟨213, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.empty)
  (.empty)

theorem verified_p1x43y43 : (pilotCapsFrom (pilotTypes 1) 3 43).all
    (fun suffix => pilotRelabelMatches hints_p1x43y43 1 (43 :: 43 :: suffix)) = true := by
  decide +kernel

def hints_p1x43y47 : PackedRelabelIndex :=
  .node 1807745023 ⟨217, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 1807679487 ⟨216, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.empty)

theorem verified_p1x43y47 : (pilotCapsFrom (pilotTypes 1) 3 47).all
    (fun suffix => pilotRelabelMatches hints_p1x43y47 1 (43 :: 47 :: suffix)) = true := by
  decide +kernel

def hints_p1x43y63 : PackedRelabelIndex :=
  .empty

theorem verified_p1x43y63 : (pilotCapsFrom (pilotTypes 1) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p1x43y63 1 (43 :: 63 :: suffix)) = true := by
  decide +kernel

def hints_p1x47y47 : PackedRelabelIndex :=
  .node 1874853887 ⟨219, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 1874788351 ⟨218, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.empty)

theorem verified_p1x47y47 : (pilotCapsFrom (pilotTypes 1) 3 47).all
    (fun suffix => pilotRelabelMatches hints_p1x47y47 1 (47 :: 47 :: suffix)) = true := by
  decide +kernel

def hints_p1x47y63 : PackedRelabelIndex :=
  .node 1879048191 ⟨220, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.empty)
  (.empty)

theorem verified_p1x47y63 : (pilotCapsFrom (pilotTypes 1) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p1x47y63 1 (47 :: 63 :: suffix)) = true := by
  decide +kernel

def hints_p1x63y63 : PackedRelabelIndex :=
  .empty

theorem verified_p1x63y63 : (pilotCapsFrom (pilotTypes 1) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p1x63y63 1 (63 :: 63 :: suffix)) = true := by
  decide +kernel

#print axioms verified_p2x03y03
#print axioms verified_p2x03y15
#print axioms verified_p2x03y63
#print axioms verified_p2x15y15
#print axioms verified_p2x15y63
#print axioms verified_p2x63y63
#print axioms verified_p1x03y03
#print axioms verified_p1x03y15
#print axioms verified_p1x03y39
#print axioms verified_p1x03y43
#print axioms verified_p1x03y47
#print axioms verified_p1x03y63
#print axioms verified_p1x15y15
#print axioms verified_p1x15y39
#print axioms verified_p1x15y43
#print axioms verified_p1x15y47
#print axioms verified_p1x15y63
#print axioms verified_p1x39y39
#print axioms verified_p1x39y43
#print axioms verified_p1x39y47
#print axioms verified_p1x39y63
#print axioms verified_p1x43y43
#print axioms verified_p1x43y47
#print axioms verified_p1x43y63
#print axioms verified_p1x47y47
#print axioms verified_p1x47y63
#print axioms verified_p1x63y63

end FiniteTopology.HighTarget.R865OrdinaryFour245
