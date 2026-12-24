module

public import FiniteTopologySortedLayerWideSupportBanks

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideGeometryPilot

set_option maxRecDepth 30000
set_option maxHeartbeats 0


def initial : Rows := [0, 0, 0, 0, 15, 15]

def rows : Array Rows := #[
  [2032, 2032, 1584, 1584, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 1776, 1840, 1584, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 1840, 1584, 1536, 1536, 0, 0, 0, 0, 0],
  [1776, 1776, 1840, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 1776, 1840, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 1840, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 1840, 1840, 1792, 1792, 0, 0, 0, 0, 0],
  [1776, 1904, 1968, 1584, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 1904, 1968, 1584, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 1648, 1712, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [1776, 1904, 1712, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 1904, 1712, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [1776, 1904, 1968, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 1904, 1968, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 1904, 1968, 1840, 1792, 1792, 0, 0, 0, 0, 0],
  [2032, 2032, 1968, 1584, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 1712, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [1776, 1776, 1968, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 1776, 1968, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 1968, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 1968, 1840, 1792, 1792, 0, 0, 0, 0, 0],
  [1904, 1904, 1968, 1968, 1536, 1536, 0, 0, 0, 0, 0],
  [1904, 1904, 1968, 1968, 1792, 1792, 0, 0, 0, 0, 0],
  [2032, 1648, 1968, 1968, 1536, 1536, 0, 0, 0, 0, 0],
  [1776, 1904, 1968, 1968, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 1904, 1968, 1968, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 1904, 1968, 1968, 1792, 1792, 0, 0, 0, 0, 0],
  [2032, 2032, 1968, 1968, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 1968, 1968, 1792, 1792, 0, 0, 0, 0, 0],
  [2032, 2032, 1968, 1968, 1920, 1920, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 1584, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 1776, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 1840, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 1840, 1792, 1792, 0, 0, 0, 0, 0],
  [2032, 1776, 1904, 1968, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 1904, 1968, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 1904, 1968, 1792, 1792, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 1968, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 1968, 1792, 1792, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 1968, 1920, 1920, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 2032, 1536, 1536, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 2032, 1792, 1792, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 2032, 1920, 1920, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 2032, 1984, 1984, 0, 0, 0, 0, 0]]

def direct : PackedRelabelIndex := (.node 35993673663 ⟨25, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35714654143 ⟨10, #[0, 3, 1, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 35184123839 ⟨10, #[0, 2, 3, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 35176570815 ⟨14, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35172376511 ⟨6, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35171508159 ⟨1, #[1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35171442623 ⟨1, #[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35171426239 ⟨1, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35171393471 ⟨0, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35171491775 ⟨1, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35171459007 ⟨2, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35171557311 ⟨4, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35171540927 ⟨3, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35171524543 ⟨2, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35171590079 ⟨5, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35171573695 ⟨4, #[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)))
  (.node 35175718847 ⟨11, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35175653311 ⟨8, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35175636927 ⟨7, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35175620543 ⟨1, #[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35175702463 ⟨10, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35175686079 ⟨9, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35175767999 ⟨12, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35175751615 ⟨11, #[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 35175735231 ⟨10, #[0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35175784383 ⟨13, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty))))
  (.node 35179880383 ⟨11, #[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 35177832383 ⟨10, #[2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 35177783231 ⟨10, #[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 35177750463 ⟨8, #[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35177734079 ⟨1, #[2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35177815999 ⟨11, #[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35177799615 ⟨9, #[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35177881535 ⟨13, #[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35177865151 ⟨11, #[2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 35177848767 ⟨12, #[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35179847615 ⟨15, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35178667967 ⟨14, #[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)))
  (.node 35179978687 ⟨19, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35179929535 ⟨17, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35179913151 ⟨16, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35179896767 ⟨11, #[1, 0, 3, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35179962303 ⟨18, #[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35179945919 ⟨18, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35184091071 ⟨7, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35184074687 ⟨1, #[0, 2, 3, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35180765119 ⟨20, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35184107455 ⟨8, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)))))
  (.node 35192528831 ⟨23, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35188301759 ⟨15, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35186204607 ⟨8, #[1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35184172991 ⟨13, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35184156607 ⟨12, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35184140223 ⟨11, #[0, 2, 3, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35186188223 ⟨1, #[2, 0, 3, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35184959423 ⟨14, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35186253759 ⟨11, #[2, 0, 3, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 35186237375 ⟨12, #[1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35186220991 ⟨10, #[2, 0, 3, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35187056575 ⟨14, #[1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35186270143 ⟨13, #[1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)))
  (.node 35190415295 ⟨3, #[2, 3, 0, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35188350911 ⟨18, #[1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35188334527 ⟨18, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35188318143 ⟨17, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35189153727 ⟨20, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35188367295 ⟨19, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35190464447 ⟨21, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35190448063 ⟨17, #[3, 2, 0, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35190431679 ⟨17, #[2, 3, 0, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35191250879 ⟨22, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty))))
  (.node 35712524223 ⟨2, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35195445183 ⟨26, #[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35193348031 ⟨26, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35192561599 ⟨25, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35192545215 ⟨24, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35194658751 ⟨25, #[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35194642367 ⟨23, #[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35298205631 ⟨29, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35197542335 ⟨28, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35196755903 ⟨27, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35712507839 ⟨1, #[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35712491455 ⟨0, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)))
  (.node 35712638911 ⟨4, #[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35712589759 ⟨4, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35712573375 ⟨3, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35712556991 ⟨1, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35712622527 ⟨2, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35712606143 ⟨1, #[1, 3, 0, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35714604991 ⟨1, #[2, 1, 0, 3, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35713441727 ⟨6, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35712655295 ⟨5, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35714621375 ⟨8, #[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty))))))
  (.node 35730218943 ⟨20, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35721043903 ⟨13, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35716800447 ⟨11, #[1, 3, 0, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 35714752447 ⟨13, #[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35714703295 ⟨9, #[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35714686911 ⟨12, #[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35714670527 ⟨10, #[2, 1, 0, 3, 4, 5, 7, 6, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35714736063 ⟨11, #[2, 1, 0, 3, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 35714719679 ⟨11, #[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35716751295 ⟨11, #[0, 3, 1, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 35716718527 ⟨15, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35715538879 ⟨14, #[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35716784063 ⟨18, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35716767679 ⟨17, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)))
  (.node 35720961983 ⟨10, #[0, 3, 2, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 35716849599 ⟨19, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35716833215 ⟨18, #[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35716816831 ⟨16, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35720945599 ⟨1, #[0, 3, 2, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35717636031 ⟨20, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35721011135 ⟨8, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35720994751 ⟨7, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35720978367 ⟨11, #[0, 3, 2, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35721027519 ⟨12, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty))))
  (.node 35725221823 ⟨24, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35723124671 ⟨17, #[3, 0, 2, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35723075519 ⟨17, #[2, 0, 3, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35723059135 ⟨3, #[2, 0, 3, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35721830335 ⟨14, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35723108287 ⟨17, #[0, 3, 1, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 35723091903 ⟨10, #[2, 3, 0, 1, 4, 5, 7, 8, 6, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35725172671 ⟨23, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35723927487 ⟨22, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35723141055 ⟨21, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35725205439 ⟨18, #[0, 3, 1, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 35725189055 ⟨12, #[1, 3, 0, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  .empty
  .empty)
  .empty)))
  (.node 35727335359 ⟨13, #[1, 3, 0, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35727286207 ⟨1, #[2, 3, 0, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35726024639 ⟨26, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35725238207 ⟨25, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35727318975 ⟨11, #[2, 3, 0, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 35727302591 ⟨8, #[1, 3, 0, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35729416127 ⟨18, #[1, 3, 0, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35729399743 ⟨15, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35728121791 ⟨14, #[1, 3, 0, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35729432511 ⟨19, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)))))
  (.node 35985268671 ⟨16, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35983138751 ⟨1, #[3, 1, 0, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35835076543 ⟨29, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35732316095 ⟨26, #[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35731529663 ⟨25, #[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35731513279 ⟨23, #[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35734413247 ⟨28, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35733626815 ⟨27, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35983089599 ⟨3, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35983056831 ⟨2, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35983040447 ⟨0, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35983122367 ⟨4, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35983105983 ⟨1, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)))
  (.node 35985186751 ⟨17, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35983187903 ⟨5, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35983171519 ⟨2, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35983155135 ⟨4, #[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35985153983 ⟨15, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35983974335 ⟨6, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35985235903 ⟨11, #[3, 1, 0, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 35985219519 ⟨18, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35985203135 ⟨11, #[3, 0, 1, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35985252287 ⟨18, #[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty))))
  (.node 35991494591 ⟨1, #[3, 0, 2, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35989430207 ⟨10, #[2, 3, 1, 0, 4, 5, 8, 7, 6, 9, 10]⟩
  (.node 35989381055 ⟨3, #[0, 2, 3, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35986071487 ⟨20, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35985285055 ⟨19, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35989413823 ⟨17, #[0, 2, 3, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35989397439 ⟨10, #[2, 1, 3, 0, 4, 5, 8, 7, 6, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35989479359 ⟨21, #[0, 2, 3, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 35989462975 ⟨17, #[3, 0, 1, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 35989446591 ⟨17, #[0, 3, 2, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35990265791 ⟨22, #[0, 2, 3, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  .empty
  .empty)))
  (.node 35992362943 ⟨14, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35991543743 ⟨12, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35991527359 ⟨7, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35991510975 ⟨11, #[3, 0, 2, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35991576511 ⟨13, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35991560127 ⟨8, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35993640895 ⟨24, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35993624511 ⟨12, #[3, 1, 0, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 35993608127 ⟨23, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35993657279 ⟨18, #[3, 0, 1, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  .empty
  .empty)))))))
  (.node 36803960767 ⟨20, #[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36262895551 ⟨36, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36253704127 ⟨31, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35999965119 ⟨19, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35996557247 ⟨14, #[3, 1, 0, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35995738047 ⟨11, #[3, 2, 0, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 35995721663 ⟨1, #[3, 2, 0, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 35994460095 ⟨26, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35995770815 ⟨13, #[3, 1, 0, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35995754431 ⟨8, #[3, 1, 0, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 35997867967 ⟨25, #[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35997851583 ⟨18, #[3, 1, 0, 2, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 35997835199 ⟨23, #[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 35999948735 ⟨15, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 35998654399 ⟨26, #[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)))
  (.node 36253622207 ⟨23, #[0, 2, 3, 1, 4, 5, 7, 8, 6, 9, 10]⟩
  (.node 36002848703 ⟨28, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36002062271 ⟨27, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36000751551 ⟨20, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36253589439 ⟨30, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36103511999 ⟨29, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 36253671359 ⟨23, #[2, 3, 0, 1, 4, 5, 7, 8, 6, 9, 10]⟩
  (.node 36253654975 ⟨31, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36253638591 ⟨23, #[2, 0, 3, 1, 4, 5, 7, 8, 6, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36253687743 ⟨31, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty))))
  (.node 36259946431 ⟨18, #[2, 0, 3, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 36257865663 ⟨12, #[1, 3, 2, 0, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 36257816511 ⟨4, #[0, 2, 3, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 36254506943 ⟨33, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36253720511 ⟨32, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36257849279 ⟨18, #[0, 2, 3, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 36257832895 ⟨12, #[1, 2, 3, 0, 4, 5, 8, 6, 7, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 36257914815 ⟨25, #[0, 2, 3, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 36257898431 ⟨24, #[0, 2, 3, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 36257882047 ⟨18, #[0, 3, 2, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36259930047 ⟨4, #[2, 0, 3, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 36258701247 ⟨26, #[0, 2, 3, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)))
  (.node 36262043583 ⟨31, #[0, 1, 3, 2, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 36259995583 ⟨18, #[3, 0, 2, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 36259979199 ⟨24, #[2, 0, 3, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 36259962815 ⟨12, #[3, 1, 2, 0, 4, 5, 8, 6, 7, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36260798399 ⟨26, #[2, 0, 3, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 36260011967 ⟨25, #[2, 0, 3, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 36262092735 ⟨34, #[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36262076351 ⟨34, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36262059967 ⟨24, #[2, 3, 0, 1, 4, 5, 7, 8, 6, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36262109119 ⟨35, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)))))
  (.node 36795572159 ⟨6, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36269187007 ⟨36, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36266270655 ⟨31, #[0, 3, 1, 2, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 36264189887 ⟨18, #[3, 2, 0, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 36264173503 ⟨18, #[2, 3, 0, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 36264157119 ⟨4, #[2, 3, 0, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36264992703 ⟨26, #[2, 3, 0, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 36264206271 ⟨25, #[2, 3, 0, 1, 4, 5, 7, 6, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 36267089855 ⟨36, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36266303423 ⟨35, #[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36266287039 ⟨34, #[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36268400575 ⟨35, #[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36268384191 ⟨31, #[3, 0, 1, 2, 4, 5, 8, 6, 7, 9, 10]⟩
  .empty
  .empty)
  .empty)))
  (.node 36794720191 ⟨2, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36371947455 ⟨39, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36271284159 ⟨38, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36270497727 ⟨37, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36794703807 ⟨1, #[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36794687423 ⟨0, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 36794769343 ⟨4, #[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36794752959 ⟨2, #[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36794736575 ⟨1, #[1, 3, 2, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36794785727 ⟨5, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty))))
  (.node 36798963647 ⟨18, #[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36796882879 ⟨13, #[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36796833727 ⟨9, #[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36796817343 ⟨8, #[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36796800959 ⟨1, #[2, 1, 3, 0, 4, 5, 8, 6, 7, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36796866495 ⟨11, #[2, 1, 3, 0, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 36796850111 ⟨11, #[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 36798930879 ⟨11, #[1, 3, 2, 0, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 36798914495 ⟨15, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36797669311 ⟨14, #[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36798947263 ⟨16, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)))
  (.node 36801077183 ⟨13, #[1, 3, 2, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36801028031 ⟨1, #[2, 3, 1, 0, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 36799766463 ⟨20, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36798980031 ⟨19, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36801060799 ⟨11, #[2, 3, 1, 0, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 36801044415 ⟨8, #[1, 3, 2, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 36803157951 ⟨18, #[1, 3, 2, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36803141567 ⟨15, #[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36801863615 ⟨14, #[1, 3, 2, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36803174335 ⟨19, #[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty))))))
  (.node 37340012479 ⟨31, #[0, 3, 2, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 37069512639 ⟨13, #[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37065318335 ⟨5, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36908818367 ⟨29, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36806057919 ⟨26, #[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36805271487 ⟨25, #[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36805255103 ⟨23, #[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 36808155071 ⟨28, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 36807368639 ⟨27, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 37065269183 ⟨1, #[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37065252799 ⟨2, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37065236415 ⟨0, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 37065301951 ⟨2, #[3, 0, 2, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37065285567 ⟨4, #[2, 1, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)))
  (.node 37067415487 ⟨19, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37067366335 ⟨11, #[3, 1, 2, 0, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 37067349951 ⟨15, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37066104767 ⟨6, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 37067399103 ⟨16, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37067382719 ⟨18, #[2, 1, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 37069479871 ⟨11, #[3, 2, 1, 0, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 37069463487 ⟨1, #[3, 2, 1, 0, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 37068201919 ⟨20, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 37069496255 ⟨8, #[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty))))
  (.node 37335785407 ⟨30, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37073690559 ⟨15, #[3, 0, 2, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37071593407 ⟨18, #[3, 1, 2, 0, 4, 5, 6, 8, 7, 9, 10]⟩
  (.node 37071577023 ⟨23, #[2, 1, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37070299071 ⟨14, #[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 37072396223 ⟨26, #[2, 1, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37071609791 ⟨25, #[2, 1, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 37075804095 ⟨27, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37074493375 ⟨20, #[3, 0, 2, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37073706943 ⟨19, #[3, 0, 2, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 37177253823 ⟨29, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37076590527 ⟨28, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)))
  (.node 37337898943 ⟨4, #[2, 3, 1, 0, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 37335834559 ⟨31, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37335818175 ⟨31, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37335801791 ⟨23, #[2, 3, 1, 0, 4, 5, 7, 8, 6, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 37336637375 ⟨33, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37335850943 ⟨32, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 37337948095 ⟨25, #[2, 3, 1, 0, 4, 5, 7, 6, 8, 9, 10]⟩
  (.node 37337931711 ⟨18, #[3, 2, 1, 0, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 37337915327 ⟨18, #[2, 3, 1, 0, 4, 5, 8, 6, 7, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 37338734527 ⟨26, #[2, 3, 1, 0, 4, 5, 7, 6, 8, 9, 10]⟩
  .empty
  .empty)))))
  (.node 37613461439 ⟨28, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37606367167 ⟨2, #[3, 2, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37342928831 ⟨36, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37340831679 ⟨36, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37340045247 ⟨35, #[0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37340028863 ⟨34, #[1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 37342142399 ⟨35, #[2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37342126015 ⟨31, #[3, 0, 2, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 37445689279 ⟨39, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37345025983 ⟨38, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37344239551 ⟨37, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 37606350783 ⟨2, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37606334399 ⟨0, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)))
  (.node 37609267135 ⟨20, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37608447935 ⟨15, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37607169983 ⟨6, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37606383551 ⟨5, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 37608480703 ⟨19, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37608464319 ⟨16, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 37611364287 ⟨20, #[3, 2, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37610577855 ⟨19, #[3, 2, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37610561471 ⟨15, #[3, 2, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 37612675007 ⟨27, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty))))
  (.node 37982560191 ⟨39, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37878996927 ⟨31, #[3, 2, 0, 1, 4, 5, 8, 6, 7, 9, 10]⟩
  (.node 37876899775 ⟨31, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37876883391 ⟨30, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37714124735 ⟨29, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 37877702591 ⟨33, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37876916159 ⟨32, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 37881110463 ⟨37, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37879799743 ⟨36, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 37879013311 ⟨35, #[2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 37881896895 ⟨38, #[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)))
  (.node 38250995647 ⟨39, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 38148235199 ⟨33, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 38147448767 ⟨32, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 38147432383 ⟨30, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 38150332351 ⟨38, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 38149545919 ⟨37, #[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty))
  (.node 38519431103 ⟨42, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 38418767807 ⟨41, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  (.node 38417981375 ⟨40, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty)
  .empty)
  (.node 51404332991 ⟨43, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩
  .empty
  .empty))))))))

def bank : RelabelBank := ⟨rows, .empty, none, direct⟩

theorem choices_exact : upperChoices initial = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 63] := by decide +kernel
theorem mins_exact : initialMinima 4 initial = true := by decide +kernel
theorem columns_exact : minimumColumnsSorted 4 2 initial = true := by decide +kernel

theorem support00_00 : scanMasks (upperChoices initial) 3 3 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (3 :: 3 :: tail)) = true := by decide +kernel

theorem support00_01 : scanMasks (upperChoices initial) 3 5 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (3 :: 5 :: tail)) = true := by decide +kernel

theorem support00_02 : scanMasks (upperChoices initial) 3 6 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (3 :: 6 :: tail)) = true := by decide +kernel

theorem support00_03 : scanMasks (upperChoices initial) 3 7 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (3 :: 7 :: tail)) = true := by decide +kernel

theorem support00_04 : scanMasks (upperChoices initial) 3 9 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (3 :: 9 :: tail)) = true := by decide +kernel

theorem support00_05 : scanMasks (upperChoices initial) 3 10 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (3 :: 10 :: tail)) = true := by decide +kernel

theorem support00_06 : scanMasks (upperChoices initial) 3 11 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (3 :: 11 :: tail)) = true := by decide +kernel

theorem support00_07 : scanMasks (upperChoices initial) 3 12 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (3 :: 12 :: tail)) = true := by decide +kernel

theorem support00_08 : scanMasks (upperChoices initial) 3 13 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (3 :: 13 :: tail)) = true := by decide +kernel

theorem support00_09 : scanMasks (upperChoices initial) 3 14 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (3 :: 14 :: tail)) = true := by decide +kernel

theorem support00_10 : scanMasks (upperChoices initial) 3 15 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (3 :: 15 :: tail)) = true := by decide +kernel

theorem support00_11 : scanMasks (upperChoices initial) 3 63 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (3 :: 63 :: tail)) = true := by decide +kernel

theorem first00 : scanMasks (upperChoices initial) 4 3 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun m => 3 ≤ m)) = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 63] := by decide +kernel
  change ((upperChoices initial).filter (fun m => 3 ≤ m)).all (fun second =>
    scanMasks (upperChoices initial) 3 second (fun tail =>
      doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: second :: tail))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, support00_00, support00_01, support00_02, support00_03, support00_04, support00_05, support00_06, support00_07, support00_08, support00_09, support00_10, support00_11]

theorem support01_00 : scanMasks (upperChoices initial) 3 5 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (5 :: 5 :: tail)) = true := by decide +kernel

theorem support01_01 : scanMasks (upperChoices initial) 3 6 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (5 :: 6 :: tail)) = true := by decide +kernel

theorem support01_02 : scanMasks (upperChoices initial) 3 7 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (5 :: 7 :: tail)) = true := by decide +kernel

theorem support01_03 : scanMasks (upperChoices initial) 3 9 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (5 :: 9 :: tail)) = true := by decide +kernel

theorem support01_04 : scanMasks (upperChoices initial) 3 10 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (5 :: 10 :: tail)) = true := by decide +kernel

theorem support01_05 : scanMasks (upperChoices initial) 3 11 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (5 :: 11 :: tail)) = true := by decide +kernel

theorem support01_06 : scanMasks (upperChoices initial) 3 12 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (5 :: 12 :: tail)) = true := by decide +kernel

theorem support01_07 : scanMasks (upperChoices initial) 3 13 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (5 :: 13 :: tail)) = true := by decide +kernel

theorem support01_08 : scanMasks (upperChoices initial) 3 14 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (5 :: 14 :: tail)) = true := by decide +kernel

theorem support01_09 : scanMasks (upperChoices initial) 3 15 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (5 :: 15 :: tail)) = true := by decide +kernel

theorem support01_10 : scanMasks (upperChoices initial) 3 63 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (5 :: 63 :: tail)) = true := by decide +kernel

theorem first01 : scanMasks (upperChoices initial) 4 5 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun m => 5 ≤ m)) = [5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 63] := by decide +kernel
  change ((upperChoices initial).filter (fun m => 5 ≤ m)).all (fun second =>
    scanMasks (upperChoices initial) 3 second (fun tail =>
      doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: second :: tail))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, support01_00, support01_01, support01_02, support01_03, support01_04, support01_05, support01_06, support01_07, support01_08, support01_09, support01_10]

theorem support02_00 : scanMasks (upperChoices initial) 3 6 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (6 :: 6 :: tail)) = true := by decide +kernel

theorem support02_01 : scanMasks (upperChoices initial) 3 7 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (6 :: 7 :: tail)) = true := by decide +kernel

theorem support02_02 : scanMasks (upperChoices initial) 3 9 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (6 :: 9 :: tail)) = true := by decide +kernel

theorem support02_03 : scanMasks (upperChoices initial) 3 10 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (6 :: 10 :: tail)) = true := by decide +kernel

theorem support02_04 : scanMasks (upperChoices initial) 3 11 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (6 :: 11 :: tail)) = true := by decide +kernel

theorem support02_05 : scanMasks (upperChoices initial) 3 12 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (6 :: 12 :: tail)) = true := by decide +kernel

theorem support02_06 : scanMasks (upperChoices initial) 3 13 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (6 :: 13 :: tail)) = true := by decide +kernel

theorem support02_07 : scanMasks (upperChoices initial) 3 14 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (6 :: 14 :: tail)) = true := by decide +kernel

theorem support02_08 : scanMasks (upperChoices initial) 3 15 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (6 :: 15 :: tail)) = true := by decide +kernel

theorem support02_09 : scanMasks (upperChoices initial) 3 63 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (6 :: 63 :: tail)) = true := by decide +kernel

theorem first02 : scanMasks (upperChoices initial) 4 6 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun m => 6 ≤ m)) = [6, 7, 9, 10, 11, 12, 13, 14, 15, 63] := by decide +kernel
  change ((upperChoices initial).filter (fun m => 6 ≤ m)).all (fun second =>
    scanMasks (upperChoices initial) 3 second (fun tail =>
      doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: second :: tail))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, support02_00, support02_01, support02_02, support02_03, support02_04, support02_05, support02_06, support02_07, support02_08, support02_09]

theorem support03_00 : scanMasks (upperChoices initial) 3 7 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (7 :: 7 :: tail)) = true := by decide +kernel

theorem support03_01 : scanMasks (upperChoices initial) 3 9 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (7 :: 9 :: tail)) = true := by decide +kernel

theorem support03_02 : scanMasks (upperChoices initial) 3 10 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (7 :: 10 :: tail)) = true := by decide +kernel

theorem support03_03 : scanMasks (upperChoices initial) 3 11 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (7 :: 11 :: tail)) = true := by decide +kernel

theorem support03_04 : scanMasks (upperChoices initial) 3 12 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (7 :: 12 :: tail)) = true := by decide +kernel

theorem support03_05 : scanMasks (upperChoices initial) 3 13 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (7 :: 13 :: tail)) = true := by decide +kernel

theorem support03_06 : scanMasks (upperChoices initial) 3 14 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (7 :: 14 :: tail)) = true := by decide +kernel

theorem support03_07 : scanMasks (upperChoices initial) 3 15 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (7 :: 15 :: tail)) = true := by decide +kernel

theorem support03_08 : scanMasks (upperChoices initial) 3 63 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (7 :: 63 :: tail)) = true := by decide +kernel

theorem first03 : scanMasks (upperChoices initial) 4 7 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun m => 7 ≤ m)) = [7, 9, 10, 11, 12, 13, 14, 15, 63] := by decide +kernel
  change ((upperChoices initial).filter (fun m => 7 ≤ m)).all (fun second =>
    scanMasks (upperChoices initial) 3 second (fun tail =>
      doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: second :: tail))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, support03_00, support03_01, support03_02, support03_03, support03_04, support03_05, support03_06, support03_07, support03_08]

theorem support04_00 : scanMasks (upperChoices initial) 3 9 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (9 :: 9 :: tail)) = true := by decide +kernel

theorem support04_01 : scanMasks (upperChoices initial) 3 10 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (9 :: 10 :: tail)) = true := by decide +kernel

theorem support04_02 : scanMasks (upperChoices initial) 3 11 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (9 :: 11 :: tail)) = true := by decide +kernel

theorem support04_03 : scanMasks (upperChoices initial) 3 12 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (9 :: 12 :: tail)) = true := by decide +kernel

theorem support04_04 : scanMasks (upperChoices initial) 3 13 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (9 :: 13 :: tail)) = true := by decide +kernel

theorem support04_05 : scanMasks (upperChoices initial) 3 14 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (9 :: 14 :: tail)) = true := by decide +kernel

theorem support04_06 : scanMasks (upperChoices initial) 3 15 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (9 :: 15 :: tail)) = true := by decide +kernel

theorem support04_07 : scanMasks (upperChoices initial) 3 63 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (9 :: 63 :: tail)) = true := by decide +kernel

theorem first04 : scanMasks (upperChoices initial) 4 9 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun m => 9 ≤ m)) = [9, 10, 11, 12, 13, 14, 15, 63] := by decide +kernel
  change ((upperChoices initial).filter (fun m => 9 ≤ m)).all (fun second =>
    scanMasks (upperChoices initial) 3 second (fun tail =>
      doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: second :: tail))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, support04_00, support04_01, support04_02, support04_03, support04_04, support04_05, support04_06, support04_07]

theorem support05_00 : scanMasks (upperChoices initial) 3 10 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (10 :: 10 :: tail)) = true := by decide +kernel

theorem support05_01 : scanMasks (upperChoices initial) 3 11 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (10 :: 11 :: tail)) = true := by decide +kernel

theorem support05_02 : scanMasks (upperChoices initial) 3 12 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (10 :: 12 :: tail)) = true := by decide +kernel

theorem support05_03 : scanMasks (upperChoices initial) 3 13 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (10 :: 13 :: tail)) = true := by decide +kernel

theorem support05_04 : scanMasks (upperChoices initial) 3 14 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (10 :: 14 :: tail)) = true := by decide +kernel

theorem support05_05 : scanMasks (upperChoices initial) 3 15 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (10 :: 15 :: tail)) = true := by decide +kernel

theorem support05_06 : scanMasks (upperChoices initial) 3 63 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (10 :: 63 :: tail)) = true := by decide +kernel

theorem first05 : scanMasks (upperChoices initial) 4 10 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun m => 10 ≤ m)) = [10, 11, 12, 13, 14, 15, 63] := by decide +kernel
  change ((upperChoices initial).filter (fun m => 10 ≤ m)).all (fun second =>
    scanMasks (upperChoices initial) 3 second (fun tail =>
      doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: second :: tail))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, support05_00, support05_01, support05_02, support05_03, support05_04, support05_05, support05_06]

theorem support06_00 : scanMasks (upperChoices initial) 3 11 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (11 :: 11 :: tail)) = true := by decide +kernel

theorem support06_01 : scanMasks (upperChoices initial) 3 12 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (11 :: 12 :: tail)) = true := by decide +kernel

theorem support06_02 : scanMasks (upperChoices initial) 3 13 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (11 :: 13 :: tail)) = true := by decide +kernel

theorem support06_03 : scanMasks (upperChoices initial) 3 14 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (11 :: 14 :: tail)) = true := by decide +kernel

theorem support06_04 : scanMasks (upperChoices initial) 3 15 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (11 :: 15 :: tail)) = true := by decide +kernel

theorem support06_05 : scanMasks (upperChoices initial) 3 63 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (11 :: 63 :: tail)) = true := by decide +kernel

theorem first06 : scanMasks (upperChoices initial) 4 11 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun m => 11 ≤ m)) = [11, 12, 13, 14, 15, 63] := by decide +kernel
  change ((upperChoices initial).filter (fun m => 11 ≤ m)).all (fun second =>
    scanMasks (upperChoices initial) 3 second (fun tail =>
      doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: second :: tail))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, support06_00, support06_01, support06_02, support06_03, support06_04, support06_05]

theorem support07_00 : scanMasks (upperChoices initial) 3 12 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (12 :: 12 :: tail)) = true := by decide +kernel

theorem support07_01 : scanMasks (upperChoices initial) 3 13 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (12 :: 13 :: tail)) = true := by decide +kernel

theorem support07_02 : scanMasks (upperChoices initial) 3 14 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (12 :: 14 :: tail)) = true := by decide +kernel

theorem support07_03 : scanMasks (upperChoices initial) 3 15 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (12 :: 15 :: tail)) = true := by decide +kernel

theorem support07_04 : scanMasks (upperChoices initial) 3 63 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (12 :: 63 :: tail)) = true := by decide +kernel

theorem first07 : scanMasks (upperChoices initial) 4 12 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (12 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun m => 12 ≤ m)) = [12, 13, 14, 15, 63] := by decide +kernel
  change ((upperChoices initial).filter (fun m => 12 ≤ m)).all (fun second =>
    scanMasks (upperChoices initial) 3 second (fun tail =>
      doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (12 :: second :: tail))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, support07_00, support07_01, support07_02, support07_03, support07_04]

theorem support08_00 : scanMasks (upperChoices initial) 3 13 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (13 :: 13 :: tail)) = true := by decide +kernel

theorem support08_01 : scanMasks (upperChoices initial) 3 14 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (13 :: 14 :: tail)) = true := by decide +kernel

theorem support08_02 : scanMasks (upperChoices initial) 3 15 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (13 :: 15 :: tail)) = true := by decide +kernel

theorem support08_03 : scanMasks (upperChoices initial) 3 63 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (13 :: 63 :: tail)) = true := by decide +kernel

theorem first08 : scanMasks (upperChoices initial) 4 13 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun m => 13 ≤ m)) = [13, 14, 15, 63] := by decide +kernel
  change ((upperChoices initial).filter (fun m => 13 ≤ m)).all (fun second =>
    scanMasks (upperChoices initial) 3 second (fun tail =>
      doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: second :: tail))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, support08_00, support08_01, support08_02, support08_03]

theorem support09_00 : scanMasks (upperChoices initial) 3 14 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (14 :: 14 :: tail)) = true := by decide +kernel

theorem support09_01 : scanMasks (upperChoices initial) 3 15 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (14 :: 15 :: tail)) = true := by decide +kernel

theorem support09_02 : scanMasks (upperChoices initial) 3 63 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (14 :: 63 :: tail)) = true := by decide +kernel

theorem first09 : scanMasks (upperChoices initial) 4 14 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun m => 14 ≤ m)) = [14, 15, 63] := by decide +kernel
  change ((upperChoices initial).filter (fun m => 14 ≤ m)).all (fun second =>
    scanMasks (upperChoices initial) 3 second (fun tail =>
      doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: second :: tail))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, support09_00, support09_01, support09_02]

theorem support10_00 : scanMasks (upperChoices initial) 3 15 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (15 :: 15 :: tail)) = true := by decide +kernel

theorem support10_01 : scanMasks (upperChoices initial) 3 63 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (15 :: 63 :: tail)) = true := by decide +kernel

theorem first10 : scanMasks (upperChoices initial) 4 15 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun m => 15 ≤ m)) = [15, 63] := by decide +kernel
  change ((upperChoices initial).filter (fun m => 15 ≤ m)).all (fun second =>
    scanMasks (upperChoices initial) 3 second (fun tail =>
      doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: second :: tail))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, support10_00, support10_01]

theorem support11_00 : scanMasks (upperChoices initial) 3 63 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial
      (63 :: 63 :: tail)) = true := by decide +kernel

theorem first11 : scanMasks (upperChoices initial) 4 63 (fun tail =>
    doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (63 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun m => 63 ≤ m)) = [63] := by decide +kernel
  change ((upperChoices initial).filter (fun m => 63 ≤ m)).all (fun second =>
    scanMasks (upperChoices initial) 3 second (fun tail =>
      doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (63 :: second :: tail))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, support11_00]

theorem checked_block : wideSupportLowerBlock 4 2 5 bank initial = true := by
  apply wideSupportLowerBlock_of_firsts (count := 4)
  intro first present
  simp only [choices_exact, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first00
  · exact first01
  · exact first02
  · exact first03
  · exact first04
  · exact first05
  · exact first06
  · exact first07
  · exact first08
  · exact first09
  · exact first10
  · exact first11

#print axioms choices_exact
#print axioms mins_exact
#print axioms columns_exact
#print axioms checked_block

end FiniteTopology.SortedLayerCatalogue.Shape425WideGeometryPilot
