module

public import FiniteTopologyR865OrdinaryFour245Relabeling

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hints_p0x47y51 : PackedRelabelIndex :=
  .node 802127359 ⟨151, #[0, 1, 4, 5, 3, 2, 9, 6, 7, 8, 10]⟩
  (.node 802111231 ⟨87, #[0, 1, 5, 4, 3, 2, 9, 6, 7, 8, 10]⟩
    (.node 802110971 ⟨80, #[0, 1, 4, 5, 3, 2, 10, 6, 7, 8, 9]⟩
      (.node 802110719 ⟨56, #[0, 1, 4, 5, 3, 2, 9, 6, 7, 8, 10]⟩
        (.empty)
        (.empty))
      (.node 802110975 ⟨87, #[0, 1, 4, 5, 3, 2, 9, 6, 7, 8, 10]⟩
        (.empty)
        (.empty)))
    (.node 802127355 ⟨145, #[0, 1, 4, 5, 3, 2, 10, 6, 7, 8, 9]⟩
      (.node 802111487 ⟨98, #[0, 1, 4, 5, 3, 2, 8, 6, 7, 9, 10]⟩
        (.empty)
        (.empty))
      (.empty)))
  (.node 802143999 ⟨151, #[0, 1, 5, 4, 3, 2, 9, 6, 7, 8, 10]⟩
    (.node 802127615 ⟨157, #[0, 1, 4, 5, 3, 2, 9, 6, 7, 8, 10]⟩
      (.node 802127611 ⟨145, #[0, 1, 5, 4, 3, 2, 10, 6, 9, 7, 8]⟩
        (.empty)
        (.empty))
      (.node 802127871 ⟨165, #[0, 1, 4, 5, 3, 2, 8, 6, 7, 9, 10]⟩
        (.empty)
        (.empty)))
    (.node 802160639 ⟨174, #[0, 1, 4, 5, 3, 2, 7, 6, 8, 9, 10]⟩
      (.node 802144255 ⟨165, #[0, 1, 5, 4, 3, 2, 8, 6, 7, 9, 10]⟩
        (.empty)
        (.empty))
      (.empty)))

theorem verified_p0x47y51 : (pilotCapsFrom (pilotTypes 0) 3 51).all
    (fun suffix => pilotRelabelMatches hints_p0x47y51 0 (47 :: 51 :: suffix)) = true := by
  decide +kernel

def hints_p0x47y55 : PackedRelabelIndex :=
  .node 803176447 ⟨184, #[0, 1, 2, 5, 4, 3, 8, 6, 7, 9, 10]⟩
  (.node 803176187 ⟨180, #[0, 1, 4, 5, 3, 2, 10, 6, 7, 8, 9]⟩
    (.node 803175935 ⟨178, #[0, 1, 2, 5, 4, 3, 9, 6, 7, 8, 10]⟩
      (.node 803175931 ⟨177, #[0, 1, 3, 5, 4, 2, 9, 6, 7, 8, 10]⟩
        (.empty)
        (.empty))
      (.empty))
    (.node 803176191 ⟨183, #[0, 1, 3, 5, 4, 2, 8, 6, 7, 9, 10]⟩
      (.empty)
      (.empty)))
  (.node 803192831 ⟨187, #[0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10]⟩
    (.node 803192575 ⟨183, #[0, 1, 5, 3, 4, 2, 8, 9, 6, 7, 10]⟩
      (.node 803192571 ⟨177, #[0, 1, 5, 3, 4, 2, 9, 10, 6, 7, 8]⟩
        (.empty)
        (.empty))
      (.empty))
    (.node 803209215 ⟨188, #[0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty)))

theorem verified_p0x47y55 : (pilotCapsFrom (pilotTypes 0) 3 55).all
    (fun suffix => pilotRelabelMatches hints_p0x47y55 0 (47 :: 55 :: suffix)) = true := by
  decide +kernel

def hints_p0x47y59 : PackedRelabelIndex :=
  .node 804241407 ⟨184, #[0, 1, 5, 2, 4, 3, 8, 6, 7, 9, 10]⟩
  (.node 804241151 ⟨178, #[0, 1, 5, 2, 4, 3, 9, 6, 7, 8, 10]⟩
    (.empty)
    (.empty))
  (.node 804257791 ⟨188, #[0, 1, 4, 2, 5, 3, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))

theorem verified_p0x47y59 : (pilotCapsFrom (pilotTypes 0) 3 59).all
    (fun suffix => pilotRelabelMatches hints_p0x47y59 0 (47 :: 59 :: suffix)) = true := by
  decide +kernel

def hints_p0x47y63 : PackedRelabelIndex :=
  .node 805306367 ⟨189, #[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]⟩
  (.empty)
  (.empty)

theorem verified_p0x47y63 : (pilotCapsFrom (pilotTypes 0) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p0x47y63 0 (47 :: 63 :: suffix)) = true := by
  decide +kernel

def hints_p0x51y51 : PackedRelabelIndex :=
  .node 869236735 ⟨88, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
  (.node 869236479 ⟨81, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
    (.node 869220351 ⟨57, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.empty))
  (.node 869269503 ⟨99, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
    (.node 869253119 ⟨88, #[0, 1, 5, 4, 2, 3, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.empty))

theorem verified_p0x51y51 : (pilotCapsFrom (pilotTypes 0) 3 51).all
    (fun suffix => pilotRelabelMatches hints_p0x51y51 0 (51 :: 51 :: suffix)) = true := by
  decide +kernel

def hints_p0x51y55 : PackedRelabelIndex :=
  .node 870301439 ⟨146, #[0, 1, 5, 4, 2, 3, 6, 9, 7, 8, 10]⟩
  (.node 870285055 ⟨146, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
    (.node 870285051 ⟨143, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.node 870285311 ⟨152, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty)))
  (.node 870318079 ⟨166, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
    (.node 870301695 ⟨158, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.empty))

theorem verified_p0x51y55 : (pilotCapsFrom (pilotTypes 0) 3 55).all
    (fun suffix => pilotRelabelMatches hints_p0x51y55 0 (51 :: 55 :: suffix)) = true := by
  decide +kernel

def hints_p0x51y59 : PackedRelabelIndex :=
  .node 871366655 ⟨166, #[0, 1, 5, 4, 2, 3, 6, 7, 8, 9, 10]⟩
  (.node 871350271 ⟨152, #[0, 1, 5, 4, 2, 3, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.empty)

theorem verified_p0x51y59 : (pilotCapsFrom (pilotTypes 0) 3 59).all
    (fun suffix => pilotRelabelMatches hints_p0x51y59 0 (51 :: 59 :: suffix)) = true := by
  decide +kernel

def hints_p0x51y63 : PackedRelabelIndex :=
  .node 872415231 ⟨175, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
  (.empty)
  (.empty)

theorem verified_p0x51y63 : (pilotCapsFrom (pilotTypes 0) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p0x51y63 0 (51 :: 63 :: suffix)) = true := by
  decide +kernel

def hints_p0x55y55 : PackedRelabelIndex :=
  .node 937410299 ⟨176, #[0, 1, 5, 4, 2, 3, 9, 10, 6, 7, 8]⟩
  (.node 937393919 ⟨178, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
    (.node 937393915 ⟨176, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.node 937394175 ⟨179, #[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty)))
  (.node 937410559 ⟨184, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
    (.node 937410303 ⟨181, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty))
    (.node 937426943 ⟨185, #[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10]⟩
      (.empty)
      (.empty)))

theorem verified_p0x55y55 : (pilotCapsFrom (pilotTypes 0) 3 55).all
    (fun suffix => pilotRelabelMatches hints_p0x55y55 0 (55 :: 55 :: suffix)) = true := by
  decide +kernel

def hints_p0x55y59 : PackedRelabelIndex :=
  .node 938459135 ⟨184, #[0, 1, 5, 4, 2, 3, 8, 6, 7, 9, 10]⟩
  (.node 938458879 ⟨178, #[0, 1, 5, 4, 2, 3, 9, 6, 7, 8, 10]⟩
    (.empty)
    (.empty))
  (.node 938475519 ⟨188, #[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))

theorem verified_p0x55y59 : (pilotCapsFrom (pilotTypes 0) 3 59).all
    (fun suffix => pilotRelabelMatches hints_p0x55y59 0 (55 :: 59 :: suffix)) = true := by
  decide +kernel

def hints_p0x55y63 : PackedRelabelIndex :=
  .node 939524095 ⟨189, #[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10]⟩
  (.empty)
  (.empty)

theorem verified_p0x55y63 : (pilotCapsFrom (pilotTypes 0) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p0x55y63 0 (55 :: 63 :: suffix)) = true := by
  decide +kernel

def hints_p0x59y59 : PackedRelabelIndex :=
  .node 1005584383 ⟨185, #[0, 1, 5, 2, 3, 4, 6, 7, 8, 9, 10]⟩
  (.node 1005567999 ⟨179, #[0, 1, 5, 2, 3, 4, 6, 7, 8, 9, 10]⟩
    (.empty)
    (.empty))
  (.empty)

theorem verified_p0x59y59 : (pilotCapsFrom (pilotTypes 0) 3 59).all
    (fun suffix => pilotRelabelMatches hints_p0x59y59 0 (59 :: 59 :: suffix)) = true := by
  decide +kernel

def hints_p0x59y63 : PackedRelabelIndex :=
  .node 1006632959 ⟨189, #[0, 1, 5, 2, 3, 4, 6, 7, 8, 9, 10]⟩
  (.empty)
  (.empty)

theorem verified_p0x59y63 : (pilotCapsFrom (pilotTypes 0) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p0x59y63 0 (59 :: 63 :: suffix)) = true := by
  decide +kernel

def hints_p0x63y63 : PackedRelabelIndex :=
  .node 1073741823 ⟨190, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.empty)
  (.empty)

theorem verified_p0x63y63 : (pilotCapsFrom (pilotTypes 0) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p0x63y63 0 (63 :: 63 :: suffix)) = true := by
  decide +kernel

#print axioms verified_p0x47y51
#print axioms verified_p0x47y55
#print axioms verified_p0x47y59
#print axioms verified_p0x47y63
#print axioms verified_p0x51y51
#print axioms verified_p0x51y55
#print axioms verified_p0x51y59
#print axioms verified_p0x51y63
#print axioms verified_p0x55y55
#print axioms verified_p0x55y59
#print axioms verified_p0x55y63
#print axioms verified_p0x59y59
#print axioms verified_p0x59y63
#print axioms verified_p0x63y63

end FiniteTopology.HighTarget.R865OrdinaryFour245
