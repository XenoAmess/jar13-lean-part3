module

public import FiniteTopologyModernSevenTightSplitBank

@[expose] public section

set_option maxRecDepth 65000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routesr5m2part0 : List SplitRoute := [
  ⟨(24,232),12,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(24,240),12,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(40,216),12,![0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(40,240),12,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(48,216),12,![0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(48,232),12,![0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(56,200),13,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(56,208),13,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(56,224),13,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(72,184),12,![0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]⟩,
  ⟨(72,240),12,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(80,184),12,![0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]⟩,
  ⟨(80,232),12,![0, 1, 2, 5, 4, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(88,168),13,![0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩,
  ⟨(88,176),13,![0, 1, 2, 4, 3, 6, 5, 7, 8, 9, 10, 11]⟩,
  ⟨(88,224),13,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(96,184),12,![0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]⟩,
  ⟨(96,216),12,![0, 1, 2, 5, 6, 4, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(104,152),13,![0, 1, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨(104,176),13,![0, 1, 2, 4, 6, 3, 5, 7, 8, 9, 10, 11]⟩,
  ⟨(104,208),13,![0, 1, 2, 4, 6, 5, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(112,152),13,![0, 1, 2, 6, 3, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨(112,168),13,![0, 1, 2, 6, 4, 3, 5, 7, 8, 9, 10, 11]⟩,
  ⟨(112,200),13,![0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]⟩
]

private theorem checked_routesr5m2part0 : routesr5m2part0.all (fun e => e.check 5 2) = true := by
  decide +kernel

private def routesr5m2part1 : List SplitRoute := [
  ⟨(120,136),12,![0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 11, 10]⟩,
  ⟨(120,144),12,![0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 11, 10]⟩,
  ⟨(120,160),12,![0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 11, 10]⟩,
  ⟨(120,192),12,![0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 11, 10]⟩,
  ⟨(136,120),12,![0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]⟩,
  ⟨(136,240),12,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(144,120),12,![0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]⟩,
  ⟨(144,232),12,![0, 1, 2, 5, 4, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(152,104),13,![0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩,
  ⟨(152,112),13,![0, 1, 2, 4, 3, 6, 7, 5, 8, 9, 10, 11]⟩,
  ⟨(152,224),13,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(160,120),12,![0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]⟩,
  ⟨(160,216),12,![0, 1, 2, 5, 6, 4, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(168,88),13,![0, 1, 2, 3, 6, 4, 7, 5, 8, 9, 10, 11]⟩,
  ⟨(168,112),13,![0, 1, 2, 4, 6, 3, 7, 5, 8, 9, 10, 11]⟩,
  ⟨(168,208),13,![0, 1, 2, 4, 6, 5, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(176,88),13,![0, 1, 2, 6, 3, 4, 7, 5, 8, 9, 10, 11]⟩,
  ⟨(176,104),13,![0, 1, 2, 6, 4, 3, 7, 5, 8, 9, 10, 11]⟩,
  ⟨(176,200),13,![0, 1, 2, 6, 4, 5, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(184,72),12,![0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 11, 10]⟩,
  ⟨(184,80),12,![0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 11, 10]⟩,
  ⟨(184,96),12,![0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 11, 10]⟩,
  ⟨(184,192),12,![0, 1, 2, 5, 6, 7, 4, 3, 8, 9, 11, 10]⟩,
  ⟨(192,120),12,![0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]⟩
]

private theorem checked_routesr5m2part1 : routesr5m2part1.all (fun e => e.check 5 2) = true := by
  decide +kernel

private def routesr5m2part2 : List SplitRoute := [
  ⟨(192,184),12,![0, 1, 2, 5, 6, 7, 4, 3, 8, 9, 10, 11]⟩,
  ⟨(200,56),13,![0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩,
  ⟨(200,112),13,![0, 1, 2, 4, 6, 7, 3, 5, 8, 9, 10, 11]⟩,
  ⟨(200,176),13,![0, 1, 2, 4, 6, 7, 5, 3, 8, 9, 10, 11]⟩,
  ⟨(208,56),13,![0, 1, 2, 6, 3, 7, 4, 5, 8, 9, 10, 11]⟩,
  ⟨(208,104),13,![0, 1, 2, 6, 4, 7, 3, 5, 8, 9, 10, 11]⟩,
  ⟨(208,168),13,![0, 1, 2, 6, 4, 7, 5, 3, 8, 9, 10, 11]⟩,
  ⟨(216,40),12,![0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(216,48),12,![0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(216,96),12,![0, 1, 2, 5, 6, 4, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(216,160),12,![0, 1, 2, 5, 6, 4, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(224,56),13,![0, 1, 2, 6, 7, 3, 4, 5, 8, 9, 10, 11]⟩,
  ⟨(224,88),13,![0, 1, 2, 6, 7, 4, 3, 5, 8, 9, 10, 11]⟩,
  ⟨(224,152),13,![0, 1, 2, 6, 7, 4, 5, 3, 8, 9, 10, 11]⟩,
  ⟨(232,24),12,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(232,48),12,![0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(232,80),12,![0, 1, 2, 5, 4, 6, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(232,144),12,![0, 1, 2, 5, 4, 6, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(240,24),12,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(240,40),12,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(240,72),12,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(240,136),12,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩
]

private theorem checked_routesr5m2part2 : routesr5m2part2.all (fun e => e.check 5 2) = true := by
  decide +kernel

private def routesr5m2 : List SplitRoute := routesr5m2part0 ++ routesr5m2part1 ++ routesr5m2part2

private theorem checksr5m2 : (routesr5m2).all (fun e => e.check 5 2) = true := by
  simp only [routesr5m2, List.all_append, checked_routesr5m2part0, checked_routesr5m2part1, checked_routesr5m2part2, Bool.and_self]

theorem splitResultr5m2 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 5 2)
    (ord : StrictOrder 12 (splitOrderRows 5 2 masks))
    (actual : HasAtlasProfile (ofRows ord ((2 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((2 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr5m2) (by decide +kernel) checksr5m2
    mem ord actual

#print axioms splitResultr5m2

private def routesr5m3part0 : List SplitRoute := [
  ⟨(3,5),14,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(3,6),14,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(5,3),14,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(5,6),15,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(6,3),14,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(6,5),15,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩
]

private theorem checked_routesr5m3part0 : routesr5m3part0.all (fun e => e.check 5 3) = true := by
  decide +kernel

private def routesr5m3 : List SplitRoute := routesr5m3part0

private theorem checksr5m3 : (routesr5m3).all (fun e => e.check 5 3) = true := by
  simp only [routesr5m3, List.all_append, checked_routesr5m3part0, Bool.and_self]

theorem splitResultr5m3 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 5 3)
    (ord : StrictOrder 12 (splitOrderRows 5 3 masks))
    (actual : HasAtlasProfile (ofRows ord ((3 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((3 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr5m3) (by decide +kernel) checksr5m3
    mem ord actual

#print axioms splitResultr5m3

private def routesr5m4part0 : List SplitRoute := [
  ⟨(3,5),14,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(3,6),14,![1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(5,3),14,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(5,6),15,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(6,3),14,![1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(6,5),15,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩
]

private theorem checked_routesr5m4part0 : routesr5m4part0.all (fun e => e.check 5 4) = true := by
  decide +kernel

private def routesr5m4 : List SplitRoute := routesr5m4part0

private theorem checksr5m4 : (routesr5m4).all (fun e => e.check 5 4) = true := by
  simp only [routesr5m4, List.all_append, checked_routesr5m4part0, Bool.and_self]

theorem splitResultr5m4 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 5 4)
    (ord : StrictOrder 12 (splitOrderRows 5 4 masks))
    (actual : HasAtlasProfile (ofRows ord ((4 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((4 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr5m4) (by decide +kernel) checksr5m4
    mem ord actual

#print axioms splitResultr5m4

private def routesr5m5part0 : List SplitRoute := [
  ⟨(3,5),14,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(3,6),14,![1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(5,3),14,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(5,6),15,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(6,3),14,![1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(6,5),15,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩
]

private theorem checked_routesr5m5part0 : routesr5m5part0.all (fun e => e.check 5 5) = true := by
  decide +kernel

private def routesr5m5 : List SplitRoute := routesr5m5part0

private theorem checksr5m5 : (routesr5m5).all (fun e => e.check 5 5) = true := by
  simp only [routesr5m5, List.all_append, checked_routesr5m5part0, Bool.and_self]

theorem splitResultr5m5 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 5 5)
    (ord : StrictOrder 12 (splitOrderRows 5 5 masks))
    (actual : HasAtlasProfile (ofRows ord ((5 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((5 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr5m5) (by decide +kernel) checksr5m5
    mem ord actual

#print axioms splitResultr5m5

private def routesr5m6part0 : List SplitRoute := [
  ⟨(3,5),14,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(3,6),14,![1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(5,3),14,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(5,6),15,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(6,3),14,![1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(6,5),15,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩
]

private theorem checked_routesr5m6part0 : routesr5m6part0.all (fun e => e.check 5 6) = true := by
  decide +kernel

private def routesr5m6 : List SplitRoute := routesr5m6part0

private theorem checksr5m6 : (routesr5m6).all (fun e => e.check 5 6) = true := by
  simp only [routesr5m6, List.all_append, checked_routesr5m6part0, Bool.and_self]

theorem splitResultr5m6 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 5 6)
    (ord : StrictOrder 12 (splitOrderRows 5 6 masks))
    (actual : HasAtlasProfile (ofRows ord ((6 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((6 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr5m6) (by decide +kernel) checksr5m6
    mem ord actual

#print axioms splitResultr5m6

private def routesr5m7part0 : List SplitRoute := [
  ⟨(3,5),14,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(3,6),14,![1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(5,3),14,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(5,6),15,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(6,3),14,![1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(6,5),15,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩
]

private theorem checked_routesr5m7part0 : routesr5m7part0.all (fun e => e.check 5 7) = true := by
  decide +kernel

private def routesr5m7 : List SplitRoute := routesr5m7part0

private theorem checksr5m7 : (routesr5m7).all (fun e => e.check 5 7) = true := by
  simp only [routesr5m7, List.all_append, checked_routesr5m7part0, Bool.and_self]

theorem splitResultr5m7 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 5 7)
    (ord : StrictOrder 12 (splitOrderRows 5 7 masks))
    (actual : HasAtlasProfile (ofRows ord ((7 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((7 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr5m7) (by decide +kernel) checksr5m7
    mem ord actual

#print axioms splitResultr5m7

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
