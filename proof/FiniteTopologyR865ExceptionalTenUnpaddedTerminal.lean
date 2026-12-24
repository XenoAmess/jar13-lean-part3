module

public import FiniteTopologyR865ExceptionalTenUnpaddedWindow00
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow01
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow02
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow03
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow04
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow05
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow06
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow07
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow08
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow09
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow10
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow11
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow12
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow13
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow14
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow15
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow16
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow17
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow18
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow19
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow20
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow21
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow22
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow23
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow24
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow25
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow26
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow27
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow28
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow29
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow30
public import FiniteTopologyR865ExceptionalTenUnpaddedWindow31

@[expose] public section

namespace FiniteTopology.R865ExceptionalTenUnpadded
open Topology HighDepthRiseInsertion ThirteenExceptionalTenCoreMarkCheck

set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem all_checked : ∀ k : Fin 32, window k.val = true := by
  intro k
  fin_cases k
  · exact checked_window_00
  · exact checked_window_01
  · exact checked_window_02
  · exact checked_window_03
  · exact checked_window_04
  · exact checked_window_05
  · exact checked_window_06
  · exact checked_window_07
  · exact checked_window_08
  · exact checked_window_09
  · exact checked_window_10
  · exact checked_window_11
  · exact checked_window_12
  · exact checked_window_13
  · exact checked_window_14
  · exact checked_window_15
  · exact checked_window_16
  · exact checked_window_17
  · exact checked_window_18
  · exact checked_window_19
  · exact checked_window_20
  · exact checked_window_21
  · exact checked_window_22
  · exact checked_window_23
  · exact checked_window_24
  · exact checked_window_25
  · exact checked_window_26
  · exact checked_window_27
  · exact checked_window_28
  · exact checked_window_29
  · exact checked_window_30
  · exact checked_window_31

theorem excludes_actual_loss_on_exceptional_ten_survivor
    {P : Type*} [PartialOrder P] [Finite P] [DecidableEq P] {x : P}
    {order : StrictOrder 10 exceptionalRow}
    (labels : CategoryOrder order ≃o {z : P // z ≠ x})
    (weak : IsWeakPoint x)
    (sourceCover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (absent : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2) :
    False :=
  exclusion_of_checked_windows labels weak sourceCover absent all_checked

#print axioms all_checked
#print axioms excludes_actual_loss_on_exceptional_ten_survivor

end FiniteTopology.R865ExceptionalTenUnpadded
