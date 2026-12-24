module

public import FiniteTopologySharpRise345Roster
public import FiniteTopologySharpFiveBind345Interface00
public import FiniteTopologySharpFiveBind345Interface01
public import FiniteTopologySharpFiveBind345Interface02
public import FiniteTopologySharpFiveBind345Interface03
public import FiniteTopologySharpFiveBind345Interface04
public import FiniteTopologySharpFiveBind345Interface05
public import FiniteTopologySharpFiveBind345Interface06
public import FiniteTopologySharpFiveBind345Interface07

@[expose] public section

namespace FiniteTopology.SharpFiveResidual.Bind345

set_option maxRecDepth 4000
set_option maxHeartbeats 0

attribute [local irreducible]
  HighTarget.Shape345.rows0000
  HighTarget.Shape345.rows0001
  HighTarget.Shape345.rows0002
  HighTarget.Shape345.rows0003
  HighTarget.Shape345.rows0004
  HighTarget.Shape345.rows0005
  HighTarget.Shape345.rows0006
  HighTarget.Shape345.rows0007
  HighTarget.Shape345.rows0008
  HighTarget.Shape345.rows0009
  HighTarget.Shape345.rows0010
  HighTarget.Shape345.rows0011
  HighTarget.Shape345.rows0012
  HighTarget.Shape345.rows0013
  HighTarget.Shape345.rows0014
  HighTarget.Shape345.rows0015
  HighTarget.Shape345.rows0016
  HighTarget.Shape345.rows0017
  HighTarget.Shape345.rows0018
  HighTarget.Shape345.rows0019
  HighTarget.Shape345.rows0020
  HighTarget.Shape345.rows0021
  HighTarget.Shape345.rows0022
  HighTarget.Shape345.rows0023
  HighTarget.Shape345.rows0024
  HighTarget.Shape345.rows0025
  HighTarget.Shape345.rows0026
  HighTarget.Shape345.rows0027
  HighTarget.Shape345.rows0028

private def suffixRows28 : Array Rows := HighTarget.Shape345.rows0028

private theorem certifiedSuffix28 {r : Rows}
    (listed : r ∈ suffixRows28) : CertifiedRow r := by
  unfold suffixRows28 at listed
  exact certifiedGroup28 listed

private def suffixRows27 : Array Rows := HighTarget.Shape345.rows0027 ++ suffixRows28

private theorem certifiedSuffix27 {r : Rows}
    (listed : r ∈ suffixRows27) : CertifiedRow r := by
  unfold suffixRows27 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0027 suffixRows28
    (@certifiedGroup27) (@certifiedSuffix28) r listed

private def suffixRows26 : Array Rows := HighTarget.Shape345.rows0026 ++ suffixRows27

private theorem certifiedSuffix26 {r : Rows}
    (listed : r ∈ suffixRows26) : CertifiedRow r := by
  unfold suffixRows26 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0026 suffixRows27
    (@certifiedGroup26) (@certifiedSuffix27) r listed

private def suffixRows25 : Array Rows := HighTarget.Shape345.rows0025 ++ suffixRows26

private theorem certifiedSuffix25 {r : Rows}
    (listed : r ∈ suffixRows25) : CertifiedRow r := by
  unfold suffixRows25 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0025 suffixRows26
    (@certifiedGroup25) (@certifiedSuffix26) r listed

private def suffixRows24 : Array Rows := HighTarget.Shape345.rows0024 ++ suffixRows25

private theorem certifiedSuffix24 {r : Rows}
    (listed : r ∈ suffixRows24) : CertifiedRow r := by
  unfold suffixRows24 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0024 suffixRows25
    (@certifiedGroup24) (@certifiedSuffix25) r listed

private def suffixRows23 : Array Rows := HighTarget.Shape345.rows0023 ++ suffixRows24

private theorem certifiedSuffix23 {r : Rows}
    (listed : r ∈ suffixRows23) : CertifiedRow r := by
  unfold suffixRows23 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0023 suffixRows24
    (@certifiedGroup23) (@certifiedSuffix24) r listed

private def suffixRows22 : Array Rows := HighTarget.Shape345.rows0022 ++ suffixRows23

private theorem certifiedSuffix22 {r : Rows}
    (listed : r ∈ suffixRows22) : CertifiedRow r := by
  unfold suffixRows22 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0022 suffixRows23
    (@certifiedGroup22) (@certifiedSuffix23) r listed

private def suffixRows21 : Array Rows := HighTarget.Shape345.rows0021 ++ suffixRows22

private theorem certifiedSuffix21 {r : Rows}
    (listed : r ∈ suffixRows21) : CertifiedRow r := by
  unfold suffixRows21 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0021 suffixRows22
    (@certifiedGroup21) (@certifiedSuffix22) r listed

private def suffixRows20 : Array Rows := HighTarget.Shape345.rows0020 ++ suffixRows21

private theorem certifiedSuffix20 {r : Rows}
    (listed : r ∈ suffixRows20) : CertifiedRow r := by
  unfold suffixRows20 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0020 suffixRows21
    (@certifiedGroup20) (@certifiedSuffix21) r listed

private def suffixRows19 : Array Rows := HighTarget.Shape345.rows0019 ++ suffixRows20

private theorem certifiedSuffix19 {r : Rows}
    (listed : r ∈ suffixRows19) : CertifiedRow r := by
  unfold suffixRows19 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0019 suffixRows20
    (@certifiedGroup19) (@certifiedSuffix20) r listed

private def suffixRows18 : Array Rows := HighTarget.Shape345.rows0018 ++ suffixRows19

private theorem certifiedSuffix18 {r : Rows}
    (listed : r ∈ suffixRows18) : CertifiedRow r := by
  unfold suffixRows18 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0018 suffixRows19
    (@certifiedGroup18) (@certifiedSuffix19) r listed

private def suffixRows17 : Array Rows := HighTarget.Shape345.rows0017 ++ suffixRows18

private theorem certifiedSuffix17 {r : Rows}
    (listed : r ∈ suffixRows17) : CertifiedRow r := by
  unfold suffixRows17 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0017 suffixRows18
    (@certifiedGroup17) (@certifiedSuffix18) r listed

private def suffixRows16 : Array Rows := HighTarget.Shape345.rows0016 ++ suffixRows17

private theorem certifiedSuffix16 {r : Rows}
    (listed : r ∈ suffixRows16) : CertifiedRow r := by
  unfold suffixRows16 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0016 suffixRows17
    (@certifiedGroup16) (@certifiedSuffix17) r listed

private def suffixRows15 : Array Rows := HighTarget.Shape345.rows0015 ++ suffixRows16

private theorem certifiedSuffix15 {r : Rows}
    (listed : r ∈ suffixRows15) : CertifiedRow r := by
  unfold suffixRows15 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0015 suffixRows16
    (@certifiedGroup15) (@certifiedSuffix16) r listed

private def suffixRows14 : Array Rows := HighTarget.Shape345.rows0014 ++ suffixRows15

private theorem certifiedSuffix14 {r : Rows}
    (listed : r ∈ suffixRows14) : CertifiedRow r := by
  unfold suffixRows14 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0014 suffixRows15
    (@certifiedGroup14) (@certifiedSuffix15) r listed

private def suffixRows13 : Array Rows := HighTarget.Shape345.rows0013 ++ suffixRows14

private theorem certifiedSuffix13 {r : Rows}
    (listed : r ∈ suffixRows13) : CertifiedRow r := by
  unfold suffixRows13 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0013 suffixRows14
    (@certifiedGroup13) (@certifiedSuffix14) r listed

private def suffixRows12 : Array Rows := HighTarget.Shape345.rows0012 ++ suffixRows13

private theorem certifiedSuffix12 {r : Rows}
    (listed : r ∈ suffixRows12) : CertifiedRow r := by
  unfold suffixRows12 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0012 suffixRows13
    (@certifiedGroup12) (@certifiedSuffix13) r listed

private def suffixRows11 : Array Rows := HighTarget.Shape345.rows0011 ++ suffixRows12

private theorem certifiedSuffix11 {r : Rows}
    (listed : r ∈ suffixRows11) : CertifiedRow r := by
  unfold suffixRows11 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0011 suffixRows12
    (@certifiedGroup11) (@certifiedSuffix12) r listed

private def suffixRows10 : Array Rows := HighTarget.Shape345.rows0010 ++ suffixRows11

private theorem certifiedSuffix10 {r : Rows}
    (listed : r ∈ suffixRows10) : CertifiedRow r := by
  unfold suffixRows10 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0010 suffixRows11
    (@certifiedGroup10) (@certifiedSuffix11) r listed

private def suffixRows09 : Array Rows := HighTarget.Shape345.rows0009 ++ suffixRows10

private theorem certifiedSuffix09 {r : Rows}
    (listed : r ∈ suffixRows09) : CertifiedRow r := by
  unfold suffixRows09 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0009 suffixRows10
    (@certifiedGroup09) (@certifiedSuffix10) r listed

private def suffixRows08 : Array Rows := HighTarget.Shape345.rows0008 ++ suffixRows09

private theorem certifiedSuffix08 {r : Rows}
    (listed : r ∈ suffixRows08) : CertifiedRow r := by
  unfold suffixRows08 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0008 suffixRows09
    (@certifiedGroup08) (@certifiedSuffix09) r listed

private def suffixRows07 : Array Rows := HighTarget.Shape345.rows0007 ++ suffixRows08

private theorem certifiedSuffix07 {r : Rows}
    (listed : r ∈ suffixRows07) : CertifiedRow r := by
  unfold suffixRows07 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0007 suffixRows08
    (@certifiedGroup07) (@certifiedSuffix08) r listed

private def suffixRows06 : Array Rows := HighTarget.Shape345.rows0006 ++ suffixRows07

private theorem certifiedSuffix06 {r : Rows}
    (listed : r ∈ suffixRows06) : CertifiedRow r := by
  unfold suffixRows06 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0006 suffixRows07
    (@certifiedGroup06) (@certifiedSuffix07) r listed

private def suffixRows05 : Array Rows := HighTarget.Shape345.rows0005 ++ suffixRows06

private theorem certifiedSuffix05 {r : Rows}
    (listed : r ∈ suffixRows05) : CertifiedRow r := by
  unfold suffixRows05 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0005 suffixRows06
    (@certifiedGroup05) (@certifiedSuffix06) r listed

private def suffixRows04 : Array Rows := HighTarget.Shape345.rows0004 ++ suffixRows05

private theorem certifiedSuffix04 {r : Rows}
    (listed : r ∈ suffixRows04) : CertifiedRow r := by
  unfold suffixRows04 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0004 suffixRows05
    (@certifiedGroup04) (@certifiedSuffix05) r listed

private def suffixRows03 : Array Rows := HighTarget.Shape345.rows0003 ++ suffixRows04

private theorem certifiedSuffix03 {r : Rows}
    (listed : r ∈ suffixRows03) : CertifiedRow r := by
  unfold suffixRows03 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0003 suffixRows04
    (@certifiedGroup03) (@certifiedSuffix04) r listed

private def suffixRows02 : Array Rows := HighTarget.Shape345.rows0002 ++ suffixRows03

private theorem certifiedSuffix02 {r : Rows}
    (listed : r ∈ suffixRows02) : CertifiedRow r := by
  unfold suffixRows02 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0002 suffixRows03
    (@certifiedGroup02) (@certifiedSuffix03) r listed

private def suffixRows01 : Array Rows := HighTarget.Shape345.rows0001 ++ suffixRows02

private theorem certifiedSuffix01 {r : Rows}
    (listed : r ∈ suffixRows01) : CertifiedRow r := by
  unfold suffixRows01 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0001 suffixRows02
    (@certifiedGroup01) (@certifiedSuffix02) r listed

private def suffixRows00 : Array Rows := HighTarget.Shape345.rows0000 ++ suffixRows01

private theorem certifiedSuffix00 {r : Rows}
    (listed : r ∈ suffixRows00) : CertifiedRow r := by
  unfold suffixRows00 at listed
  exact @certifiedArrayAppend HighTarget.Shape345.rows0000 suffixRows01
    (@certifiedGroup00) (@certifiedSuffix01) r listed

private theorem roster_identical : suffixRows00 = HighTarget.Shape345.representatives345 := by
  simp only [suffixRows00, suffixRows01, suffixRows02, suffixRows03, suffixRows04, suffixRows05, suffixRows06, suffixRows07, suffixRows08, suffixRows09, suffixRows10, suffixRows11, suffixRows12, suffixRows13, suffixRows14, suffixRows15, suffixRows16, suffixRows17, suffixRows18, suffixRows19, suffixRows20, suffixRows21, suffixRows22, suffixRows23, suffixRows24, suffixRows25, suffixRows26, suffixRows27, suffixRows28, HighTarget.Shape345.representatives345, Array.append_assoc]

theorem every_archived_row_certified {r : Rows}
    (listed : r ∈ HighTarget.Shape345.representatives345) : CertifiedRow r := by
  rw [← roster_identical] at listed
  exact certifiedSuffix00 listed

#print axioms every_archived_row_certified

end FiniteTopology.SharpFiveResidual.Bind345
