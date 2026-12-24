module

public import FiniteTopologyR865OrdinaryFour245Relabeling

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hints_p0x03y43 : PackedRelabelIndex :=
  .node 61800447 ⟨35, #[0, 1, 4, 2, 5, 3, 6, 7, 8, 9, 10]⟩
  (.node 61799679 ⟨23, #[0, 1, 5, 3, 4, 2, 6, 7, 9, 8, 10]⟩
    (.node 61784063 ⟨15, #[0, 1, 4, 2, 5, 3, 6, 7, 8, 9, 10]⟩
      (.node 61783551 ⟨14, #[0, 1, 4, 3, 5, 2, 6, 7, 8, 9, 10]⟩
        (.node 61783543 ⟨12, #[0, 1, 4, 3, 5, 2, 6, 7, 8, 9, 10]⟩
          (.empty)
          (.empty))
        (.empty))
      (.node 61799671 ⟨21, #[0, 1, 5, 3, 4, 2, 6, 7, 9, 8, 10]⟩
        (.empty)
        (.empty)))
    (.node 61799935 ⟨34, #[0, 1, 4, 3, 5, 2, 6, 7, 8, 9, 10]⟩
      (.node 61799931 ⟨28, #[0, 1, 4, 3, 5, 2, 6, 7, 8, 10, 9]⟩
        (.node 61799927 ⟨32, #[0, 1, 4, 3, 5, 2, 6, 7, 8, 9, 10]⟩
          (.empty)
          (.empty))
        (.empty))
      (.node 61800191 ⟨29, #[0, 1, 4, 2, 5, 3, 6, 7, 8, 9, 10]⟩
        (.empty)
        (.empty))))
  (.node 61832959 ⟨34, #[0, 1, 5, 3, 4, 2, 6, 7, 9, 8, 10]⟩
    (.node 61832699 ⟨32, #[0, 1, 5, 3, 4, 2, 6, 7, 9, 10, 8]⟩
      (.node 61816831 ⟨26, #[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]⟩
        (.node 61816319 ⟨23, #[0, 1, 5, 4, 3, 2, 6, 8, 7, 9, 10]⟩
          (.empty)
          (.empty))
        (.empty))
      (.node 61832703 ⟨38, #[0, 1, 4, 3, 5, 2, 6, 7, 8, 9, 10]⟩
        (.empty)
        (.empty)))
    (.node 61849599 ⟨35, #[0, 1, 5, 2, 4, 3, 6, 7, 8, 9, 10]⟩
      (.node 61833215 ⟨40, #[0, 1, 4, 3, 5, 2, 6, 7, 8, 9, 10]⟩
        (.empty)
        (.empty))
      (.node 61865983 ⟨41, #[0, 1, 4, 2, 5, 3, 6, 7, 8, 9, 10]⟩
        (.empty)
        (.empty))))

theorem verified_p0x03y43 : (pilotCapsFrom (pilotTypes 0) 3 43).all
    (fun suffix => pilotRelabelMatches hints_p0x03y43 0 (3 :: 43 :: suffix)) = true := by
  decide +kernel

def hints_p0x03y47 : PackedRelabelIndex :=
  .node 62864891 ⟨28, #[0, 1, 4, 5, 3, 2, 6, 10, 7, 8, 9]⟩
  (.node 62848507 ⟨43, #[0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10]⟩
    (.node 62848251 ⟨32, #[0, 1, 5, 4, 3, 2, 6, 9, 10, 7, 8]⟩
      (.node 62848247 ⟨32, #[0, 1, 4, 5, 3, 2, 6, 9, 10, 7, 8]⟩
        (.node 62848243 ⟨12, #[0, 1, 4, 5, 3, 2, 6, 9, 10, 7, 8]⟩
          (.empty)
          (.empty))
        (.empty))
      (.node 62848503 ⟨42, #[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10]⟩
        (.node 62848255 ⟨38, #[0, 1, 4, 5, 3, 2, 6, 8, 9, 7, 10]⟩
          (.empty)
          (.empty))
        (.empty)))
    (.node 62848767 ⟨44, #[0, 1, 4, 2, 5, 3, 6, 7, 8, 9, 10]⟩
      (.node 62848763 ⟨42, #[0, 1, 4, 2, 5, 3, 6, 7, 8, 9, 10]⟩
        (.node 62848511 ⟨44, #[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10]⟩
          (.empty)
          (.empty))
        (.empty))
      (.node 62864639 ⟨14, #[0, 1, 4, 5, 3, 2, 6, 9, 7, 8, 10]⟩
        (.node 62849023 ⟨45, #[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]⟩
          (.empty)
          (.empty))
        (.empty))))
  (.node 62881531 ⟨43, #[0, 1, 5, 3, 4, 2, 6, 9, 10, 7, 8]⟩
    (.node 62865407 ⟨40, #[0, 1, 4, 5, 3, 2, 6, 8, 7, 9, 10]⟩
      (.node 62865151 ⟨34, #[0, 1, 5, 4, 3, 2, 6, 9, 7, 8, 10]⟩
        (.node 62864895 ⟨34, #[0, 1, 4, 5, 3, 2, 6, 9, 7, 8, 10]⟩
          (.empty)
          (.empty))
        (.empty))
      (.node 62881279 ⟨44, #[0, 1, 2, 5, 4, 3, 6, 9, 7, 8, 10]⟩
        (.node 62881275 ⟨43, #[0, 1, 3, 5, 4, 2, 6, 9, 7, 8, 10]⟩
          (.empty)
          (.empty))
        (.empty)))
    (.node 62897919 ⟨44, #[0, 1, 5, 2, 4, 3, 6, 9, 7, 8, 10]⟩
      (.node 62881791 ⟨48, #[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10]⟩
        (.node 62881535 ⟨47, #[0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10]⟩
          (.empty)
          (.empty))
        (.empty))
      (.node 62914559 ⟨49, #[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]⟩
        (.node 62898175 ⟨48, #[0, 1, 4, 2, 5, 3, 6, 7, 8, 9, 10]⟩
          (.empty)
          (.empty))
        (.empty))))

theorem verified_p0x03y47 : (pilotCapsFrom (pilotTypes 0) 3 47).all
    (fun suffix => pilotRelabelMatches hints_p0x03y47 0 (3 :: 47 :: suffix)) = true := by
  decide +kernel

def hints_p0x03y51 : PackedRelabelIndex :=
  .node 63930367 ⟨35, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
  (.node 63930111 ⟨29, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
    (.node 63913983 ⟨15, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.empty))
  (.node 63963135 ⟨41, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
    (.node 63946751 ⟨35, #[0, 1, 5, 4, 2, 3, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.empty))

theorem verified_p0x03y51 : (pilotCapsFrom (pilotTypes 0) 3 51).all
    (fun suffix => pilotRelabelMatches hints_p0x03y51 0 (3 :: 51 :: suffix)) = true := by
  decide +kernel

def hints_p0x03y55 : PackedRelabelIndex :=
  .node 64995071 ⟨44, #[0, 1, 5, 4, 2, 3, 6, 9, 7, 8, 10]⟩
  (.node 64978687 ⟨44, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
    (.node 64978683 ⟨42, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.node 64978943 ⟨45, #[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty)))
  (.node 65011711 ⟨49, #[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10]⟩
    (.node 64995327 ⟨48, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.empty))

theorem verified_p0x03y55 : (pilotCapsFrom (pilotTypes 0) 3 55).all
    (fun suffix => pilotRelabelMatches hints_p0x03y55 0 (3 :: 55 :: suffix)) = true := by
  decide +kernel

def hints_p0x03y59 : PackedRelabelIndex :=
  .node 66060287 ⟨49, #[0, 1, 5, 2, 3, 4, 6, 7, 8, 9, 10]⟩
  (.node 66043903 ⟨45, #[0, 1, 5, 2, 3, 4, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.empty)

theorem verified_p0x03y59 : (pilotCapsFrom (pilotTypes 0) 3 59).all
    (fun suffix => pilotRelabelMatches hints_p0x03y59 0 (3 :: 59 :: suffix)) = true := by
  decide +kernel

def hints_p0x03y63 : PackedRelabelIndex :=
  .node 67108863 ⟨50, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.empty)
  (.empty)

theorem verified_p0x03y63 : (pilotCapsFrom (pilotTypes 0) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p0x03y63 0 (3 :: 63 :: suffix)) = true := by
  decide +kernel

#print axioms verified_p0x03y43
#print axioms verified_p0x03y47
#print axioms verified_p0x03y51
#print axioms verified_p0x03y55
#print axioms verified_p0x03y59
#print axioms verified_p0x03y63

end FiniteTopology.HighTarget.R865OrdinaryFour245
