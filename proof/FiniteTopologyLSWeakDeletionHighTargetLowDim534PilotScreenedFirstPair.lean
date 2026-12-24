module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim534PilotPreparedCache
public import FiniteTopologyLSWeakDeletionHighTargetLowDim534ExplicitFirstMatch
public import FiniteTopologyLSWeakDeletionHighTargetLowDimensionalPairGraph

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def lowDim534PilotFollowing (opts : List Nat) (chosen : Nat) : List Nat :=
  opts.filter fun later => decide (chosen ≤ later) && compatible lowDim534PilotCompatibility chosen later

def lowDim534PilotTwoOptions : List Nat := lowDim534PilotFollowing (lowDim534PilotFollowing lowDim534PilotUpperChoices 12) 51

private theorem pilotTwoOptions_value :
    lowDim534PilotTwoOptions = [51, 63, 79, 83, 95, 115, 127, 143, 147, 159, 179, 191, 195, 207, 211, 223, 243, 255] := by decide +kernel

def lowDim534PilotIdentityPrepared : RelabelLower :=
  ⟨8, lowDim534PilotInitial, [[0,1,2,3,4,5,6,7]]⟩

private def pilotScreen (upper : Rows) : Bool :=
  !(twiceCovered 8 (upper.foldl addCoverage (0,0))) ||
    let above := transposeRows (lowDim534PilotInitial ++ upper)
    !(noPrincipalUpper 12 above) ||
      (lowDimensionalPairPartitionCheck 2 12 above || pairMergeCheck 12 above)

private def pilotPreviouslyMatched (upper : Rows) : Bool :=
  (upper == [12,51,195,255]) || (upper == [12,51,207,243])

private def pilotScreenOrMatch (upper : Rows) : Bool :=
  pilotPreviouslyMatched upper || pilotScreen upper

private theorem pilotSecondWitness :
    matchPrepared 12 lowDim534IndexedBank lowDim534PilotIdentityPrepared [12,51,207,243]
      (transposeRows (lowDim534PilotInitial ++ [12,51,207,243])) = true := by
  let labels : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11]
  let target : Rows := [3808, 3808, 1280, 1280, 2560, 2560, 3072, 3072, 0, 0, 0, 0]
  have transition : relabelTransition 12 lowDim534IndexedBank lowDim534PilotIdentityPrepared [12,51,207,243] =
      some ⟨1,labels⟩ := by rfl
  have located : lowDim534IndexedBank.target? 1 = some target := by rfl
  simp only [matchPrepared, transition, located]
  decide +kernel

private theorem pilotLeafOfScreen {a b c d : Bool}
    (accepted : (a || (b || d)) = true) : (a || (b || (c || d))) = true := by
  rcases Bool.or_eq_true_iff.mp accepted with early | later
  · simp [early]
  rcases Bool.or_eq_true_iff.mp later with upper | last
  · simp [upper]
  simp [last]

private theorem pilotScreenOrMatch_sound {upper : Rows}
    (checked : pilotScreenOrMatch upper = true) :
    prunedMixedLeaf 8 12 (lowDimensionalPairPartitionCheck 2 12)
      lowDim534IndexedBank lowDim534PilotIdentityPrepared lowDim534PilotInitial upper = true := by
  rcases Bool.or_eq_true_iff.mp checked with matched | screened
  · rcases Bool.or_eq_true_iff.mp matched with first | second
    · have equal : upper = [12,51,195,255] := beq_iff_eq.mp first
      subst upper
      have matched := lowDim534IndexedBankFirstMatch
      change matchPrepared 12 lowDim534IndexedBank lowDim534PilotIdentityPrepared [12,51,195,255]
        (transposeRows (lowDim534PilotInitial ++ [12,51,195,255])) = true at matched
      simp only [prunedMixedLeaf, matched, Bool.true_or, Bool.or_true]
    · have equal : upper = [12,51,207,243] := beq_iff_eq.mp second
      subst upper
      simp only [prunedMixedLeaf, pilotSecondWitness, Bool.true_or, Bool.or_true]
  · exact pilotLeafOfScreen screened

private theorem scanFilteredLast_mono {checked actual : Rows → Bool}
    (sound : ∀ row, checked row = true → actual row = true)
    {cache : Array Bool} {count : Nat} {options : List Nat} {prior : Rows}
    (accepted : scanFilteredLast cache count options prior checked = true) :
    scanFilteredLast cache count options prior actual = true := by
  induction count generalizing options prior with
  | zero => exact sound _ accepted
  | succ count ih =>
    cases count with
    | zero =>
      apply List.all_eq_true.mpr
      intro option inOptions
      exact sound _ (List.all_eq_true.mp accepted option inOptions)
    | succ left =>
      apply List.all_eq_true.mpr
      intro option inOptions
      exact ih (List.all_eq_true.mp accepted option inOptions)

private theorem pilotOption51 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 51)
      [51,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption63 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 63)
      [63,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption79 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 79)
      [79,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption83 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 83)
      [83,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption95 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 95)
      [95,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption115 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 115)
      [115,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption127 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 127)
      [127,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption143 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 143)
      [143,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption147 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 147)
      [147,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption159 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 159)
      [159,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption179 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 179)
      [179,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption191 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 191)
      [191,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption195 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 195)
      [195,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption207 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 207)
      [207,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption211 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 211)
      [211,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption223 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 223)
      [223,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption243 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 243)
      [243,51,12] pilotScreenOrMatch = true := by
  decide +kernel

private theorem pilotOption255 :
    scanFilteredLast lowDim534PilotCompatibility 1 (lowDim534PilotFollowing lowDim534PilotTwoOptions 255)
      [255,51,12] pilotScreenOrMatch = true := by
  decide +kernel

theorem lowDim534FirstMaskPairCertified :
    scanFilteredLast lowDim534PilotCompatibility 2 lowDim534PilotTwoOptions [51,12]
      (prunedMixedLeaf 8 12 (lowDimensionalPairPartitionCheck 2 12)
        lowDim534IndexedBank lowDim534PilotIdentityPrepared lowDim534PilotInitial) = true := by
  apply scanFilteredLast_mono (fun _ good => pilotScreenOrMatch_sound good)
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen listed
  simp only [pilotTwoOptions_value, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pilotOption51
  · exact pilotOption63
  · exact pilotOption79
  · exact pilotOption83
  · exact pilotOption95
  · exact pilotOption115
  · exact pilotOption127
  · exact pilotOption143
  · exact pilotOption147
  · exact pilotOption159
  · exact pilotOption179
  · exact pilotOption191
  · exact pilotOption195
  · exact pilotOption207
  · exact pilotOption211
  · exact pilotOption223
  · exact pilotOption243
  · exact pilotOption255

#print axioms lowDim534FirstMaskPairCertified

end FiniteTopology.HighTarget
