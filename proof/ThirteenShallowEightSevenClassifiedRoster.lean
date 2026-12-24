module

public import ThirteenShallowEightSevenSeparation
public import ThirteenShallowEightSevenExclusions
public import ThirteenShallowEightSevenActualRows00
public import ThirteenShallowEightSevenActualRows01
public import ThirteenShallowEightSevenActualRows02
public import ThirteenShallowEightSevenActualRows03
public import ThirteenShallowEightSevenActualRows04
public import ThirteenShallowEightSevenActualRows05
public import ThirteenShallowEightSevenActualRows06
public import ThirteenShallowEightSevenActualRows07
public import ThirteenShallowEightSevenActualRows08
public import ThirteenShallowEightSevenActualRows09
public import ThirteenShallowEightSevenActualRows10
public import ThirteenShallowEightSevenActualRows11
public import ThirteenShallowEightSevenActualRows12
public import ThirteenShallowEightSevenActualRows13
public import ThirteenShallowEightSevenActualRows14
public import ThirteenShallowEightSevenActualRows15
public import ThirteenShallowEightSevenActualRows16
public import ThirteenShallowEightSevenActualRows17
public import ThirteenShallowEightSevenActualRows18
public import ThirteenShallowEightSevenActualRows19
public import ThirteenShallowEightSevenActualRows20
public import ThirteenShallowEightSevenActualRows21
public import ThirteenShallowEightSevenActualRows22
public import ThirteenShallowEightSevenActualRows23
public import ThirteenShallowEightSevenActualRows24
public import ThirteenShallowEightSevenActualRows25

@[expose] public section

namespace ThirteenShallowEightSeven

open FiniteTopology

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def excludedRows : List Rows := [
  [2032, 4032, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [2032, 4040, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [2032, 4064, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [2032, 4072, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [6136, 8128, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8136, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8160, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8168, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [8072, 8176, 8184, 5120, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [8088, 8168, 8176, 5120, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [8136, 8176, 8184, 5120, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [8152, 8168, 8176, 5120, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [8168, 8176, 8184, 5120, 6144, 0, 0, 0, 0, 0, 0, 0, 0]
]

def realizedRows : List Rows :=
  representatives.filter fun row => !(excludedRows.contains row)

theorem realized_rows_count : realizedRows.length = 130 := by decide +kernel

theorem realized_rows_coordinates : realizedRows = [
  [1028, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2040, 4093],
  [1052, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 12, 2028, 4093],
  [1084, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 28, 2012, 4093],
  [1148, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 60, 1980, 4093],
  [1276, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 124, 1916, 4093],
  [1532, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 252, 1788, 4093],
  [5116, 7160, 4096, 0, 0, 0, 0, 0, 0, 0, 6148, 4096, 0],
  [5884, 5116, 0, 0, 0, 0, 0, 0, 4096, 0, 4348, 5628, 0],
  [6012, 5116, 0, 0, 0, 0, 0, 4096, 0, 0, 4220, 5372, 0],
  [6076, 5116, 0, 0, 0, 0, 4096, 0, 0, 0, 4156, 5244, 0],
  [6108, 5116, 0, 0, 0, 4096, 0, 0, 0, 0, 4124, 5180, 0],
  [6124, 5116, 0, 0, 4096, 0, 0, 0, 0, 0, 4108, 5148, 0],
  [6132, 5116, 0, 4096, 0, 0, 0, 0, 0, 0, 4100, 5132, 0],
  [24, 2040, 24, 0, 0, 0, 0, 0, 0, 0, 0, 2024, 4089],
  [24, 2040, 56, 0, 0, 0, 0, 0, 0, 0, 0, 2024, 4089],
  [24, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 2024, 4089],
  [40, 2040, 24, 0, 0, 0, 0, 0, 0, 0, 0, 2008, 4089],
  [40, 2040, 24, 0, 0, 0, 0, 0, 0, 0, 0, 2032, 4089],
  [72, 2040, 56, 0, 0, 0, 0, 0, 0, 0, 0, 1976, 4089],
  [72, 2040, 56, 0, 0, 0, 0, 0, 0, 0, 0, 2032, 4089],
  [96, 2040, 24, 0, 0, 0, 0, 0, 0, 0, 0, 1976, 4089],
  [136, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1912, 4089],
  [136, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 2032, 4089],
  [192, 2040, 56, 0, 0, 0, 0, 0, 0, 0, 0, 1912, 4089],
  [384, 2040, 120, 0, 0, 0, 0, 0, 0, 0, 0, 1784, 4089],
  [6136, 8120, 6264, 0, 0, 0, 4096, 0, 0, 0, 0, 4096, 0],
  [6136, 8152, 6200, 0, 0, 4096, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8168, 6168, 0, 4096, 0, 0, 0, 0, 0, 0, 4096, 0],
  [48, 4064, 4088, 4064, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [112, 4064, 4088, 4032, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [112, 4072, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [240, 4064, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [240, 4072, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [496, 4064, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [496, 4072, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [2032, 3072, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [2032, 3584, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [2032, 3592, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [2032, 3840, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [2032, 3848, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [2032, 3968, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [2032, 3976, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0, 4089],
  [6136, 7168, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 7680, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 7680, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 7688, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 7936, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 7936, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 7936, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 7944, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 7944, 8176, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8064, 8184, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8064, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8064, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8064, 8184, 6016, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8072, 8176, 5120, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8072, 8176, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8072, 8176, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8128, 8184, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8128, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8128, 8184, 6016, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8128, 8184, 6080, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8136, 8176, 5632, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8136, 8176, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8136, 8176, 6016, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8160, 8184, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8160, 8184, 6016, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8160, 8184, 6080, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8160, 8184, 6112, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8168, 8176, 5888, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8168, 8176, 6016, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [6136, 8168, 8176, 6080, 0, 0, 0, 0, 0, 0, 0, 4096, 0],
  [7176, 8176, 8184, 5120, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [7192, 8168, 8176, 5120, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [7688, 8176, 8184, 4608, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [7688, 8176, 8184, 5120, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [7688, 8176, 8184, 5632, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [7704, 8168, 8176, 4608, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [7704, 8168, 8176, 5120, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [7944, 8176, 8184, 4352, 7680, 0, 0, 0, 0, 0, 0, 0, 0],
  [7944, 8176, 8184, 4608, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [7944, 8176, 8184, 4864, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [7944, 8176, 8184, 5120, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [7944, 8176, 8184, 5632, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [7944, 8176, 8184, 5888, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [7960, 8168, 8176, 4352, 7680, 0, 0, 0, 0, 0, 0, 0, 0],
  [7960, 8168, 8176, 4608, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [7960, 8168, 8176, 4864, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [7960, 8168, 8176, 5120, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [8072, 8176, 8184, 4224, 7936, 0, 0, 0, 0, 0, 0, 0, 0],
  [8072, 8176, 8184, 4352, 7680, 0, 0, 0, 0, 0, 0, 0, 0],
  [8072, 8176, 8184, 4480, 7680, 0, 0, 0, 0, 0, 0, 0, 0],
  [8072, 8176, 8184, 4608, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [8072, 8176, 8184, 4864, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [8072, 8176, 8184, 4992, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [8072, 8176, 8184, 5632, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [8072, 8176, 8184, 5888, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [8072, 8176, 8184, 6016, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [8088, 8168, 8176, 4224, 7936, 0, 0, 0, 0, 0, 0, 0, 0],
  [8088, 8168, 8176, 4352, 7680, 0, 0, 0, 0, 0, 0, 0, 0],
  [8088, 8168, 8176, 4480, 7680, 0, 0, 0, 0, 0, 0, 0, 0],
  [8088, 8168, 8176, 4608, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [8088, 8168, 8176, 4864, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [8136, 8176, 8184, 4160, 8064, 0, 0, 0, 0, 0, 0, 0, 0],
  [8136, 8176, 8184, 4224, 7936, 0, 0, 0, 0, 0, 0, 0, 0],
  [8136, 8176, 8184, 4288, 7936, 0, 0, 0, 0, 0, 0, 0, 0],
  [8136, 8176, 8184, 4352, 7680, 0, 0, 0, 0, 0, 0, 0, 0],
  [8136, 8176, 8184, 4480, 7680, 0, 0, 0, 0, 0, 0, 0, 0],
  [8136, 8176, 8184, 4544, 7680, 0, 0, 0, 0, 0, 0, 0, 0],
  [8136, 8176, 8184, 4864, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [8136, 8176, 8184, 4992, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [8136, 8176, 8184, 5056, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [8136, 8176, 8184, 5888, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [8136, 8176, 8184, 6016, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [8136, 8176, 8184, 6080, 6144, 0, 0, 0, 0, 0, 0, 0, 0],
  [8152, 8168, 8176, 4160, 8064, 0, 0, 0, 0, 0, 0, 0, 0],
  [8152, 8168, 8176, 4224, 7936, 0, 0, 0, 0, 0, 0, 0, 0],
  [8152, 8168, 8176, 4288, 7936, 0, 0, 0, 0, 0, 0, 0, 0],
  [8152, 8168, 8176, 4352, 7680, 0, 0, 0, 0, 0, 0, 0, 0],
  [8152, 8168, 8176, 4480, 7680, 0, 0, 0, 0, 0, 0, 0, 0],
  [8152, 8168, 8176, 4544, 7680, 0, 0, 0, 0, 0, 0, 0, 0],
  [8152, 8168, 8176, 4864, 7168, 0, 0, 0, 0, 0, 0, 0, 0],
  [8168, 8176, 8184, 4128, 8128, 0, 0, 0, 0, 0, 0, 0, 0],
  [8168, 8176, 8184, 4160, 8064, 0, 0, 0, 0, 0, 0, 0, 0],
  [8168, 8176, 8184, 4192, 8064, 0, 0, 0, 0, 0, 0, 0, 0],
  [8168, 8176, 8184, 4224, 7936, 0, 0, 0, 0, 0, 0, 0, 0],
  [8168, 8176, 8184, 4288, 7936, 0, 0, 0, 0, 0, 0, 0, 0],
  [8168, 8176, 8184, 4320, 7936, 0, 0, 0, 0, 0, 0, 0, 0],
  [8168, 8176, 8184, 4480, 7680, 0, 0, 0, 0, 0, 0, 0, 0],
  [8168, 8176, 8184, 4544, 7680, 0, 0, 0, 0, 0, 0, 0, 0]
] := by decide +kernel

theorem realized_rows_positive {r : Rows} (member : r ∈ realizedRows) :
    ∃ ord : StrictOrder 13 r, MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord 12) 8 1 7 1 ∧
    NoSameColorBeat (fun p : CategoryOrder ord => p = (show CategoryOrder ord from (12 : Fin 13))) := by
  rw [realized_rows_coordinates] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨ActualRows.N10I00.source0Order, (actual_iff_atlas _).mp ActualRows.N10I00.actual_profile,
      noSameColorBeat_of_row_check _ TenCore0.checked00.2.1⟩
  · exact ⟨ActualRows.N10I01.source0Order, (actual_iff_atlas _).mp ActualRows.N10I01.actual_profile,
      noSameColorBeat_of_row_check _ TenCore0.checked01.2.1⟩
  · exact ⟨ActualRows.N10I02.source0Order, (actual_iff_atlas _).mp ActualRows.N10I02.actual_profile,
      noSameColorBeat_of_row_check _ TenCore0.checked02.2.1⟩
  · exact ⟨ActualRows.N10I03.source0Order, (actual_iff_atlas _).mp ActualRows.N10I03.actual_profile,
      noSameColorBeat_of_row_check _ TenCore0.checked03.2.1⟩
  · exact ⟨ActualRows.N10I04.source0Order, (actual_iff_atlas _).mp ActualRows.N10I04.actual_profile,
      noSameColorBeat_of_row_check _ TenCore0.checked04.2.1⟩
  · exact ⟨ActualRows.N10I05.source0Order, (actual_iff_atlas _).mp ActualRows.N10I05.actual_profile,
      noSameColorBeat_of_row_check _ TenCore0.checked05.2.1⟩
  · exact ⟨ActualRows.N10I06.source0Order, (actual_iff_atlas _).mp ActualRows.N10I06.actual_profile,
      noSameColorBeat_of_row_check _ TenCore0.checked06.2.1⟩
  · exact ⟨ActualRows.N10I07.source0Order, (actual_iff_atlas _).mp ActualRows.N10I07.actual_profile,
      noSameColorBeat_of_row_check _ TenCore0.checked07.2.1⟩
  · exact ⟨ActualRows.N10I08.source0Order, (actual_iff_atlas _).mp ActualRows.N10I08.actual_profile,
      noSameColorBeat_of_row_check _ TenCore1.checked08.2.1⟩
  · exact ⟨ActualRows.N10I09.source0Order, (actual_iff_atlas _).mp ActualRows.N10I09.actual_profile,
      noSameColorBeat_of_row_check _ TenCore1.checked09.2.1⟩
  · exact ⟨ActualRows.N10I10.source0Order, (actual_iff_atlas _).mp ActualRows.N10I10.actual_profile,
      noSameColorBeat_of_row_check _ TenCore1.checked10.2.1⟩
  · exact ⟨ActualRows.N10I11.source0Order, (actual_iff_atlas _).mp ActualRows.N10I11.actual_profile,
      noSameColorBeat_of_row_check _ TenCore1.checked11.2.1⟩
  · exact ⟨ActualRows.N10I12.source0Order, (actual_iff_atlas _).mp ActualRows.N10I12.actual_profile,
      noSameColorBeat_of_row_check _ TenCore1.checked12.2.1⟩
  · exact ⟨ActualRows.N11I00.source0Order, (actual_iff_atlas _).mp ActualRows.N11I00.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore0.checked00.2.1⟩
  · exact ⟨ActualRows.N11I01.source0Order, (actual_iff_atlas _).mp ActualRows.N11I01.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore0.checked01.2.1⟩
  · exact ⟨ActualRows.N11I02.source0Order, (actual_iff_atlas _).mp ActualRows.N11I02.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore0.checked02.2.1⟩
  · exact ⟨ActualRows.N11I03.source0Order, (actual_iff_atlas _).mp ActualRows.N11I03.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore0.checked03.2.1⟩
  · exact ⟨ActualRows.N11I04.source0Order, (actual_iff_atlas _).mp ActualRows.N11I04.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore0.checked04.2.1⟩
  · exact ⟨ActualRows.N11I05.source0Order, (actual_iff_atlas _).mp ActualRows.N11I05.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore0.checked05.2.1⟩
  · exact ⟨ActualRows.N11I06.source0Order, (actual_iff_atlas _).mp ActualRows.N11I06.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore0.checked06.2.1⟩
  · exact ⟨ActualRows.N11I07.source0Order, (actual_iff_atlas _).mp ActualRows.N11I07.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore0.checked07.2.1⟩
  · exact ⟨ActualRows.N11I08.source0Order, (actual_iff_atlas _).mp ActualRows.N11I08.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore1.checked08.2.1⟩
  · exact ⟨ActualRows.N11I09.source0Order, (actual_iff_atlas _).mp ActualRows.N11I09.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore1.checked09.2.1⟩
  · exact ⟨ActualRows.N11I10.source0Order, (actual_iff_atlas _).mp ActualRows.N11I10.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore1.checked10.2.1⟩
  · exact ⟨ActualRows.N11I11.source0Order, (actual_iff_atlas _).mp ActualRows.N11I11.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore1.checked11.2.1⟩
  · exact ⟨ActualRows.N11I12.source0Order, (actual_iff_atlas _).mp ActualRows.N11I12.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore1.checked12.2.1⟩
  · exact ⟨ActualRows.N11I13.source0Order, (actual_iff_atlas _).mp ActualRows.N11I13.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore1.checked13.2.1⟩
  · exact ⟨ActualRows.N11I14.source0Order, (actual_iff_atlas _).mp ActualRows.N11I14.actual_profile,
      noSameColorBeat_of_row_check _ ElevenCore1.checked14.2.1⟩
  · exact ⟨ActualRows.N12I00.source0Order, (actual_iff_atlas _).mp ActualRows.N12I00.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore0.checked00.2.1⟩
  · exact ⟨ActualRows.N12I01.source0Order, (actual_iff_atlas _).mp ActualRows.N12I01.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore0.checked01.2.1⟩
  · exact ⟨ActualRows.N12I02.source0Order, (actual_iff_atlas _).mp ActualRows.N12I02.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore0.checked02.2.1⟩
  · exact ⟨ActualRows.N12I03.source0Order, (actual_iff_atlas _).mp ActualRows.N12I03.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore0.checked03.2.1⟩
  · exact ⟨ActualRows.N12I04.source0Order, (actual_iff_atlas _).mp ActualRows.N12I04.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore0.checked04.2.1⟩
  · exact ⟨ActualRows.N12I05.source0Order, (actual_iff_atlas _).mp ActualRows.N12I05.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore0.checked05.2.1⟩
  · exact ⟨ActualRows.N12I06.source0Order, (actual_iff_atlas _).mp ActualRows.N12I06.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore0.checked06.2.1⟩
  · exact ⟨ActualRows.N12I07.source0Order, (actual_iff_atlas _).mp ActualRows.N12I07.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore0.checked07.2.1⟩
  · exact ⟨ActualRows.N12I08.source0Order, (actual_iff_atlas _).mp ActualRows.N12I08.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore1.checked08.2.1⟩
  · exact ⟨ActualRows.N12I09.source0Order, (actual_iff_atlas _).mp ActualRows.N12I09.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore1.checked09.2.1⟩
  · exact ⟨ActualRows.N12I10.source0Order, (actual_iff_atlas _).mp ActualRows.N12I10.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore1.checked10.2.1⟩
  · exact ⟨ActualRows.N12I11.source0Order, (actual_iff_atlas _).mp ActualRows.N12I11.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore1.checked11.2.1⟩
  · exact ⟨ActualRows.N12I12.source0Order, (actual_iff_atlas _).mp ActualRows.N12I12.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore1.checked12.2.1⟩
  · exact ⟨ActualRows.N12I13.source0Order, (actual_iff_atlas _).mp ActualRows.N12I13.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore1.checked13.2.1⟩
  · exact ⟨ActualRows.N12I18.source0Order, (actual_iff_atlas _).mp ActualRows.N12I18.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore2.checked18.2.1⟩
  · exact ⟨ActualRows.N12I19.source0Order, (actual_iff_atlas _).mp ActualRows.N12I19.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore2.checked19.2.1⟩
  · exact ⟨ActualRows.N12I20.source0Order, (actual_iff_atlas _).mp ActualRows.N12I20.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore2.checked20.2.1⟩
  · exact ⟨ActualRows.N12I21.source0Order, (actual_iff_atlas _).mp ActualRows.N12I21.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore2.checked21.2.1⟩
  · exact ⟨ActualRows.N12I22.source0Order, (actual_iff_atlas _).mp ActualRows.N12I22.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore2.checked22.2.1⟩
  · exact ⟨ActualRows.N12I23.source0Order, (actual_iff_atlas _).mp ActualRows.N12I23.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore2.checked23.2.1⟩
  · exact ⟨ActualRows.N12I24.source0Order, (actual_iff_atlas _).mp ActualRows.N12I24.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore3.checked24.2.1⟩
  · exact ⟨ActualRows.N12I25.source0Order, (actual_iff_atlas _).mp ActualRows.N12I25.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore3.checked25.2.1⟩
  · exact ⟨ActualRows.N12I26.source0Order, (actual_iff_atlas _).mp ActualRows.N12I26.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore3.checked26.2.1⟩
  · exact ⟨ActualRows.N12I27.source0Order, (actual_iff_atlas _).mp ActualRows.N12I27.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore3.checked27.2.1⟩
  · exact ⟨ActualRows.N12I28.source0Order, (actual_iff_atlas _).mp ActualRows.N12I28.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore3.checked28.2.1⟩
  · exact ⟨ActualRows.N12I29.source0Order, (actual_iff_atlas _).mp ActualRows.N12I29.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore3.checked29.2.1⟩
  · exact ⟨ActualRows.N12I30.source0Order, (actual_iff_atlas _).mp ActualRows.N12I30.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore3.checked30.2.1⟩
  · exact ⟨ActualRows.N12I31.source0Order, (actual_iff_atlas _).mp ActualRows.N12I31.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore3.checked31.2.1⟩
  · exact ⟨ActualRows.N12I32.source0Order, (actual_iff_atlas _).mp ActualRows.N12I32.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore4.checked32.2.1⟩
  · exact ⟨ActualRows.N12I33.source0Order, (actual_iff_atlas _).mp ActualRows.N12I33.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore4.checked33.2.1⟩
  · exact ⟨ActualRows.N12I35.source0Order, (actual_iff_atlas _).mp ActualRows.N12I35.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore4.checked35.2.1⟩
  · exact ⟨ActualRows.N12I36.source0Order, (actual_iff_atlas _).mp ActualRows.N12I36.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore4.checked36.2.1⟩
  · exact ⟨ActualRows.N12I37.source0Order, (actual_iff_atlas _).mp ActualRows.N12I37.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore4.checked37.2.1⟩
  · exact ⟨ActualRows.N12I38.source0Order, (actual_iff_atlas _).mp ActualRows.N12I38.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore4.checked38.2.1⟩
  · exact ⟨ActualRows.N12I40.source0Order, (actual_iff_atlas _).mp ActualRows.N12I40.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore5.checked40.2.1⟩
  · exact ⟨ActualRows.N12I41.source0Order, (actual_iff_atlas _).mp ActualRows.N12I41.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore5.checked41.2.1⟩
  · exact ⟨ActualRows.N12I42.source0Order, (actual_iff_atlas _).mp ActualRows.N12I42.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore5.checked42.2.1⟩
  · exact ⟨ActualRows.N12I44.source0Order, (actual_iff_atlas _).mp ActualRows.N12I44.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore5.checked44.2.1⟩
  · exact ⟨ActualRows.N12I45.source0Order, (actual_iff_atlas _).mp ActualRows.N12I45.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore5.checked45.2.1⟩
  · exact ⟨ActualRows.N12I46.source0Order, (actual_iff_atlas _).mp ActualRows.N12I46.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore5.checked46.2.1⟩
  · exact ⟨ActualRows.N12I47.source0Order, (actual_iff_atlas _).mp ActualRows.N12I47.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore5.checked47.2.1⟩
  · exact ⟨ActualRows.N12I49.source0Order, (actual_iff_atlas _).mp ActualRows.N12I49.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore6.checked49.2.1⟩
  · exact ⟨ActualRows.N12I50.source0Order, (actual_iff_atlas _).mp ActualRows.N12I50.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore6.checked50.2.1⟩
  · exact ⟨ActualRows.N12I51.source0Order, (actual_iff_atlas _).mp ActualRows.N12I51.actual_profile,
      noSameColorBeat_of_row_check _ TwelveCore6.checked51.2.1⟩
  · exact ⟨ActualRows.N13I00.source0Order, (actual_iff_atlas _).mp ActualRows.N13I00.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore0.checked00.2.1⟩
  · exact ⟨ActualRows.N13I01.source0Order, (actual_iff_atlas _).mp ActualRows.N13I01.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore0.checked01.2.1⟩
  · exact ⟨ActualRows.N13I02.source0Order, (actual_iff_atlas _).mp ActualRows.N13I02.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore0.checked02.2.1⟩
  · exact ⟨ActualRows.N13I03.source0Order, (actual_iff_atlas _).mp ActualRows.N13I03.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore0.checked03.2.1⟩
  · exact ⟨ActualRows.N13I04.source0Order, (actual_iff_atlas _).mp ActualRows.N13I04.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore0.checked04.2.1⟩
  · exact ⟨ActualRows.N13I05.source0Order, (actual_iff_atlas _).mp ActualRows.N13I05.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore0.checked05.2.1⟩
  · exact ⟨ActualRows.N13I06.source0Order, (actual_iff_atlas _).mp ActualRows.N13I06.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore0.checked06.2.1⟩
  · exact ⟨ActualRows.N13I07.source0Order, (actual_iff_atlas _).mp ActualRows.N13I07.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore0.checked07.2.1⟩
  · exact ⟨ActualRows.N13I08.source0Order, (actual_iff_atlas _).mp ActualRows.N13I08.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore1.checked08.2.1⟩
  · exact ⟨ActualRows.N13I09.source0Order, (actual_iff_atlas _).mp ActualRows.N13I09.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore1.checked09.2.1⟩
  · exact ⟨ActualRows.N13I10.source0Order, (actual_iff_atlas _).mp ActualRows.N13I10.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore1.checked10.2.1⟩
  · exact ⟨ActualRows.N13I11.source0Order, (actual_iff_atlas _).mp ActualRows.N13I11.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore1.checked11.2.1⟩
  · exact ⟨ActualRows.N13I12.source0Order, (actual_iff_atlas _).mp ActualRows.N13I12.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore1.checked12.2.1⟩
  · exact ⟨ActualRows.N13I13.source0Order, (actual_iff_atlas _).mp ActualRows.N13I13.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore1.checked13.2.1⟩
  · exact ⟨ActualRows.N13I14.source0Order, (actual_iff_atlas _).mp ActualRows.N13I14.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore1.checked14.2.1⟩
  · exact ⟨ActualRows.N13I15.source0Order, (actual_iff_atlas _).mp ActualRows.N13I15.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore1.checked15.2.1⟩
  · exact ⟨ActualRows.N13I16.source0Order, (actual_iff_atlas _).mp ActualRows.N13I16.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore2.checked16.2.1⟩
  · exact ⟨ActualRows.N13I17.source0Order, (actual_iff_atlas _).mp ActualRows.N13I17.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore2.checked17.2.1⟩
  · exact ⟨ActualRows.N13I18.source0Order, (actual_iff_atlas _).mp ActualRows.N13I18.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore2.checked18.2.1⟩
  · exact ⟨ActualRows.N13I19.source0Order, (actual_iff_atlas _).mp ActualRows.N13I19.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore2.checked19.2.1⟩
  · exact ⟨ActualRows.N13I20.source0Order, (actual_iff_atlas _).mp ActualRows.N13I20.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore2.checked20.2.1⟩
  · exact ⟨ActualRows.N13I21.source0Order, (actual_iff_atlas _).mp ActualRows.N13I21.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore2.checked21.2.1⟩
  · exact ⟨ActualRows.N13I22.source0Order, (actual_iff_atlas _).mp ActualRows.N13I22.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore2.checked22.2.1⟩
  · exact ⟨ActualRows.N13I24.source0Order, (actual_iff_atlas _).mp ActualRows.N13I24.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore3.checked24.2.1⟩
  · exact ⟨ActualRows.N13I25.source0Order, (actual_iff_atlas _).mp ActualRows.N13I25.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore3.checked25.2.1⟩
  · exact ⟨ActualRows.N13I26.source0Order, (actual_iff_atlas _).mp ActualRows.N13I26.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore3.checked26.2.1⟩
  · exact ⟨ActualRows.N13I27.source0Order, (actual_iff_atlas _).mp ActualRows.N13I27.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore3.checked27.2.1⟩
  · exact ⟨ActualRows.N13I28.source0Order, (actual_iff_atlas _).mp ActualRows.N13I28.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore3.checked28.2.1⟩
  · exact ⟨ActualRows.N13I29.source0Order, (actual_iff_atlas _).mp ActualRows.N13I29.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore3.checked29.2.1⟩
  · exact ⟨ActualRows.N13I30.source0Order, (actual_iff_atlas _).mp ActualRows.N13I30.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore3.checked30.2.1⟩
  · exact ⟨ActualRows.N13I31.source0Order, (actual_iff_atlas _).mp ActualRows.N13I31.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore3.checked31.2.1⟩
  · exact ⟨ActualRows.N13I33.source0Order, (actual_iff_atlas _).mp ActualRows.N13I33.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore4.checked33.2.1⟩
  · exact ⟨ActualRows.N13I34.source0Order, (actual_iff_atlas _).mp ActualRows.N13I34.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore4.checked34.2.1⟩
  · exact ⟨ActualRows.N13I35.source0Order, (actual_iff_atlas _).mp ActualRows.N13I35.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore4.checked35.2.1⟩
  · exact ⟨ActualRows.N13I36.source0Order, (actual_iff_atlas _).mp ActualRows.N13I36.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore4.checked36.2.1⟩
  · exact ⟨ActualRows.N13I37.source0Order, (actual_iff_atlas _).mp ActualRows.N13I37.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore4.checked37.2.1⟩
  · exact ⟨ActualRows.N13I38.source0Order, (actual_iff_atlas _).mp ActualRows.N13I38.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore4.checked38.2.1⟩
  · exact ⟨ActualRows.N13I39.source0Order, (actual_iff_atlas _).mp ActualRows.N13I39.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore4.checked39.2.1⟩
  · exact ⟨ActualRows.N13I40.source0Order, (actual_iff_atlas _).mp ActualRows.N13I40.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore5.checked40.2.1⟩
  · exact ⟨ActualRows.N13I41.source0Order, (actual_iff_atlas _).mp ActualRows.N13I41.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore5.checked41.2.1⟩
  · exact ⟨ActualRows.N13I43.source0Order, (actual_iff_atlas _).mp ActualRows.N13I43.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore5.checked43.2.1⟩
  · exact ⟨ActualRows.N13I44.source0Order, (actual_iff_atlas _).mp ActualRows.N13I44.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore5.checked44.2.1⟩
  · exact ⟨ActualRows.N13I45.source0Order, (actual_iff_atlas _).mp ActualRows.N13I45.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore5.checked45.2.1⟩
  · exact ⟨ActualRows.N13I46.source0Order, (actual_iff_atlas _).mp ActualRows.N13I46.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore5.checked46.2.1⟩
  · exact ⟨ActualRows.N13I47.source0Order, (actual_iff_atlas _).mp ActualRows.N13I47.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore5.checked47.2.1⟩
  · exact ⟨ActualRows.N13I48.source0Order, (actual_iff_atlas _).mp ActualRows.N13I48.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore6.checked48.2.1⟩
  · exact ⟨ActualRows.N13I49.source0Order, (actual_iff_atlas _).mp ActualRows.N13I49.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore6.checked49.2.1⟩
  · exact ⟨ActualRows.N13I50.source0Order, (actual_iff_atlas _).mp ActualRows.N13I50.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore6.checked50.2.1⟩
  · exact ⟨ActualRows.N13I51.source0Order, (actual_iff_atlas _).mp ActualRows.N13I51.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore6.checked51.2.1⟩
  · exact ⟨ActualRows.N13I52.source0Order, (actual_iff_atlas _).mp ActualRows.N13I52.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore6.checked52.2.1⟩
  · exact ⟨ActualRows.N13I54.source0Order, (actual_iff_atlas _).mp ActualRows.N13I54.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore6.checked54.2.1⟩
  · exact ⟨ActualRows.N13I55.source0Order, (actual_iff_atlas _).mp ActualRows.N13I55.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore6.checked55.2.1⟩
  · exact ⟨ActualRows.N13I56.source0Order, (actual_iff_atlas _).mp ActualRows.N13I56.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore7.checked56.2.1⟩
  · exact ⟨ActualRows.N13I57.source0Order, (actual_iff_atlas _).mp ActualRows.N13I57.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore7.checked57.2.1⟩
  · exact ⟨ActualRows.N13I58.source0Order, (actual_iff_atlas _).mp ActualRows.N13I58.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore7.checked58.2.1⟩
  · exact ⟨ActualRows.N13I59.source0Order, (actual_iff_atlas _).mp ActualRows.N13I59.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore7.checked59.2.1⟩
  · exact ⟨ActualRows.N13I60.source0Order, (actual_iff_atlas _).mp ActualRows.N13I60.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore7.checked60.2.1⟩
  · exact ⟨ActualRows.N13I61.source0Order, (actual_iff_atlas _).mp ActualRows.N13I61.actual_profile,
      noSameColorBeat_of_row_check _ ThirteenCore7.checked61.2.1⟩

theorem excluded_rows_negative {r : Rows} (member : r ∈ excludedRows) (ord : StrictOrder 13 r) :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord 12) 8 1 7 1 := by
  simp only [excludedRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Exclusions.N12I14.marked_profile_excluded
  · exact Exclusions.N12I15.marked_profile_excluded
  · exact Exclusions.N12I16.marked_profile_excluded
  · exact Exclusions.N12I17.marked_profile_excluded
  · exact Exclusions.N12I34.marked_profile_excluded
  · exact Exclusions.N12I39.marked_profile_excluded
  · exact Exclusions.N12I43.marked_profile_excluded
  · exact Exclusions.N12I48.marked_profile_excluded
  · exact Exclusions.N13I23.marked_profile_excluded
  · exact Exclusions.N13I32.marked_profile_excluded
  · exact Exclusions.N13I42.marked_profile_excluded
  · exact Exclusions.N13I53.marked_profile_excluded
  · exact Exclusions.N13I62.marked_profile_excluded

theorem candidate_atlas_iff_mem_realizedRows {r : Rows} (member : r ∈ representatives) (ord : StrictOrder 13 r) :
    MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord 12) 8 1 7 1 ↔ r ∈ realizedRows := by
  constructor
  · intro profile
    apply List.mem_filter.mpr
    refine ⟨member, ?_⟩
    have no : excludedRows.contains r = false := Bool.eq_false_iff.mpr fun listed =>
      excluded_rows_negative (List.contains_iff_mem.mp listed) ord profile
    simp only [no, Bool.not_false]
  · intro listed
    obtain ⟨other, positive, _⟩ := realized_rows_positive listed
    exact positive

theorem realized_rows_pairwise_nonisomorphic :
    realizedRows.Pairwise (fun a b => ∀ (left : StrictOrder 13 a) (right : StrictOrder 13 b),
      ¬ ∃ iso : CategoryOrder left ≃o CategoryOrder right,
        iso (show CategoryOrder left from (12 : Fin 13)) = (show CategoryOrder right from (12 : Fin 13))) := by
  have separated : realizedRows.Pairwise (fun a b => ¬ MarkedRelabels a b) :=
    candidate_marked_separation.sublist List.filter_sublist
  apply separated.imp
  intro a b no left right
  rintro ⟨iso, pin⟩
  exact no (markedRows_relabel_of_orderIso left right iso pin)

#print axioms realized_rows_count
#print axioms realized_rows_positive
#print axioms excluded_rows_negative
#print axioms candidate_atlas_iff_mem_realizedRows
#print axioms realized_rows_pairwise_nonisomorphic

end ThirteenShallowEightSeven
