module

public import FiniteTopologyTwelveOrdinarySevenThreeConditionalCatalogue
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys
public import FiniteTopologyTwelveSevenThreeModernR439Part00
public import FiniteTopologyTwelveSevenThreeModernR439Part01
public import FiniteTopologyTwelveSevenThreeModernR439Part02
public import FiniteTopologyTwelveSevenThreeModernR439Part03
public import FiniteTopologyTwelveSevenThreeModernR439Part04
public import FiniteTopologyTwelveSevenThreeModernR439Part05
public import FiniteTopologyTwelveSevenThreeModernR439Part06
public import FiniteTopologyTwelveSevenThreeModernR439Part07
public import FiniteTopologyTwelveSevenThreeModernR439Part08
public import FiniteTopologyTwelveSevenThreeModernR439Part09
public import FiniteTopologyTwelveSevenThreeModernR439Part10
public import FiniteTopologyTwelveSevenThreeModernR439Part11
public import FiniteTopologyTwelveSevenThreeModernR439Part12
public import FiniteTopologyTwelveSevenThreeModernR439Part13

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

open Topology CategoricalFence

def originalR439TargetKeys : List Rows :=
  R439Part00.keys
    ++ R439Part01.keys
    ++ R439Part02.keys
    ++ R439Part03.keys
    ++ R439Part04.keys
    ++ R439Part05.keys
    ++ R439Part06.keys
    ++ R439Part07.keys
    ++ R439Part08.keys
    ++ R439Part09.keys
    ++ R439Part10.keys
    ++ R439Part11.keys
    ++ R439Part12.keys
    ++ R439Part13.keys

theorem originalR439TargetKeys_eq : originalR439TargetKeys = archivedDeniedTargetKeys.toList := rfl

private theorem joinTargetDenials {left right : List Rows}
    (leftDenies : TargetDenials left) (rightDenies : TargetDenials right) :
    TargetDenials (left ++ right) := by
  intro target listed order
  rcases List.mem_append.mp listed with inLeft | inRight
  · exact leftDenies inLeft order
  · exact rightDenies inRight order

theorem r439_target_denials : TargetDenials archivedDeniedTargetKeys.toList := by
  rw [← originalR439TargetKeys_eq]
  exact joinTargetDenials R439Part00.denies (joinTargetDenials R439Part01.denies (joinTargetDenials R439Part02.denies (joinTargetDenials R439Part03.denies (joinTargetDenials R439Part04.denies (joinTargetDenials R439Part05.denies (joinTargetDenials R439Part06.denies (joinTargetDenials R439Part07.denies (joinTargetDenials R439Part08.denies (joinTargetDenials R439Part09.denies (joinTargetDenials R439Part10.denies (joinTargetDenials R439Part11.denies (joinTargetDenials R439Part12.denies (R439Part13.denies)))))))))))))

#print axioms originalR439TargetKeys_eq
#print axioms r439_target_denials

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
