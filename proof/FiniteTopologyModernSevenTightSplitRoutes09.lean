module

public import FiniteTopologyModernSevenTightSplitBank

@[expose] public section

set_option maxRecDepth 65000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routesr7m3part0 : List SplitRoute := [
  ⟨(3,5),31,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(3,6),31,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(5,3),31,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(5,6),31,![1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(6,3),31,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(6,5),31,![1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩
]

private theorem checked_routesr7m3part0 : routesr7m3part0.all (fun e => e.check 7 3) = true := by
  decide +kernel

private def routesr7m3 : List SplitRoute := routesr7m3part0

private theorem checksr7m3 : (routesr7m3).all (fun e => e.check 7 3) = true := by
  simp only [routesr7m3, List.all_append, checked_routesr7m3part0, Bool.and_self]

theorem splitResultr7m3 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 7 3)
    (ord : StrictOrder 12 (splitOrderRows 7 3 masks))
    (actual : HasAtlasProfile (ofRows ord ((3 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((3 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr7m3) (by decide +kernel) checksr7m3
    mem ord actual

#print axioms splitResultr7m3

private def routesr7m4part0 : List SplitRoute := [
  ⟨(3,5),31,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(3,6),31,![1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(5,3),31,![0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(5,6),31,![1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(6,3),31,![1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(6,5),31,![1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 11, 10]⟩
]

private theorem checked_routesr7m4part0 : routesr7m4part0.all (fun e => e.check 7 4) = true := by
  decide +kernel

private def routesr7m4 : List SplitRoute := routesr7m4part0

private theorem checksr7m4 : (routesr7m4).all (fun e => e.check 7 4) = true := by
  simp only [routesr7m4, List.all_append, checked_routesr7m4part0, Bool.and_self]

theorem splitResultr7m4 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 7 4)
    (ord : StrictOrder 12 (splitOrderRows 7 4 masks))
    (actual : HasAtlasProfile (ofRows ord ((4 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((4 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr7m4) (by decide +kernel) checksr7m4
    mem ord actual

#print axioms splitResultr7m4

private def routesr7m5part0 : List SplitRoute := [
  ⟨(3,5),31,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(3,6),31,![1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(5,3),31,![0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(5,6),31,![1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨(6,3),31,![1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩,
  ⟨(6,5),31,![1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 11, 10]⟩
]

private theorem checked_routesr7m5part0 : routesr7m5part0.all (fun e => e.check 7 5) = true := by
  decide +kernel

private def routesr7m5 : List SplitRoute := routesr7m5part0

private theorem checksr7m5 : (routesr7m5).all (fun e => e.check 7 5) = true := by
  simp only [routesr7m5, List.all_append, checked_routesr7m5part0, Bool.and_self]

theorem splitResultr7m5 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 7 5)
    (ord : StrictOrder 12 (splitOrderRows 7 5 masks))
    (actual : HasAtlasProfile (ofRows ord ((5 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((5 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr7m5) (by decide +kernel) checksr7m5
    mem ord actual

#print axioms splitResultr7m5

private def routesr7m6part0 : List SplitRoute := [
  ⟨(3,5),31,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(3,6),31,![1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(5,3),31,![0, 1, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(5,6),31,![1, 2, 0, 4, 5, 6, 3, 7, 8, 9, 10, 11]⟩,
  ⟨(6,3),31,![1, 0, 2, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩,
  ⟨(6,5),31,![1, 2, 0, 4, 5, 6, 3, 7, 8, 9, 11, 10]⟩
]

private theorem checked_routesr7m6part0 : routesr7m6part0.all (fun e => e.check 7 6) = true := by
  decide +kernel

private def routesr7m6 : List SplitRoute := routesr7m6part0

private theorem checksr7m6 : (routesr7m6).all (fun e => e.check 7 6) = true := by
  simp only [routesr7m6, List.all_append, checked_routesr7m6part0, Bool.and_self]

theorem splitResultr7m6 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 7 6)
    (ord : StrictOrder 12 (splitOrderRows 7 6 masks))
    (actual : HasAtlasProfile (ofRows ord ((6 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((6 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr7m6) (by decide +kernel) checksr7m6
    mem ord actual

#print axioms splitResultr7m6

private def routesr7m7part0 : List SplitRoute := [
  ⟨(3,5),31,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(3,6),31,![1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(5,3),31,![0, 1, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(5,6),31,![1, 2, 0, 4, 5, 6, 7, 3, 8, 9, 10, 11]⟩,
  ⟨(6,3),31,![1, 0, 2, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩,
  ⟨(6,5),31,![1, 2, 0, 4, 5, 6, 7, 3, 8, 9, 11, 10]⟩
]

private theorem checked_routesr7m7part0 : routesr7m7part0.all (fun e => e.check 7 7) = true := by
  decide +kernel

private def routesr7m7 : List SplitRoute := routesr7m7part0

private theorem checksr7m7 : (routesr7m7).all (fun e => e.check 7 7) = true := by
  simp only [routesr7m7, List.all_append, checked_routesr7m7part0, Bool.and_self]

theorem splitResultr7m7 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 7 7)
    (ord : StrictOrder 12 (splitOrderRows 7 7 masks))
    (actual : HasAtlasProfile (ofRows ord ((7 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((7 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr7m7) (by decide +kernel) checksr7m7
    mem ord actual

#print axioms splitResultr7m7

private def routesr7m8part0 : List SplitRoute := [
  ⟨(3,5),31,![0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩,
  ⟨(3,6),31,![1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩,
  ⟨(5,3),31,![0, 1, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩,
  ⟨(5,6),31,![1, 2, 0, 4, 5, 6, 7, 8, 3, 9, 10, 11]⟩,
  ⟨(6,3),31,![1, 0, 2, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩,
  ⟨(6,5),31,![1, 2, 0, 4, 5, 6, 7, 8, 3, 9, 11, 10]⟩
]

private theorem checked_routesr7m8part0 : routesr7m8part0.all (fun e => e.check 7 8) = true := by
  decide +kernel

private def routesr7m8 : List SplitRoute := routesr7m8part0

private theorem checksr7m8 : (routesr7m8).all (fun e => e.check 7 8) = true := by
  simp only [routesr7m8, List.all_append, checked_routesr7m8part0, Bool.and_self]

theorem splitResultr7m8 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 7 8)
    (ord : StrictOrder 12 (splitOrderRows 7 8 masks))
    (actual : HasAtlasProfile (ofRows ord ((8 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((8 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr7m8) (by decide +kernel) checksr7m8
    mem ord actual

#print axioms splitResultr7m8

private def routesr7m9part0 : List SplitRoute := [
  ⟨(3,5),31,![0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 10, 11]⟩,
  ⟨(3,6),31,![1, 0, 2, 4, 5, 6, 7, 8, 9, 3, 10, 11]⟩,
  ⟨(5,3),31,![0, 1, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩,
  ⟨(5,6),31,![1, 2, 0, 4, 5, 6, 7, 8, 9, 3, 10, 11]⟩,
  ⟨(6,3),31,![1, 0, 2, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩,
  ⟨(6,5),31,![1, 2, 0, 4, 5, 6, 7, 8, 9, 3, 11, 10]⟩
]

private theorem checked_routesr7m9part0 : routesr7m9part0.all (fun e => e.check 7 9) = true := by
  decide +kernel

private def routesr7m9 : List SplitRoute := routesr7m9part0

private theorem checksr7m9 : (routesr7m9).all (fun e => e.check 7 9) = true := by
  simp only [routesr7m9, List.all_append, checked_routesr7m9part0, Bool.and_self]

theorem splitResultr7m9 {{masks : Nat × Nat}} (mem : masks ∈ splitPairs 7 9)
    (ord : StrictOrder 12 (splitOrderRows 7 9 masks))
    (actual : HasAtlasProfile (ofRows ord ((9 : Fin 10).castSucc.castSucc)) 7 2 7 1) :
    ∃ slot, Represents (ofRows ord ((9 : Fin 10).castSucc.castSucc)) slot :=
  splitResult_of_checked_routes (entries := routesr7m9) (by decide +kernel) checksr7m9
    mem ord actual

#print axioms splitResultr7m9

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
