module

public import FiniteTopologyTwelveSevenReducibleRouteSupport
public import FiniteTopologyTwelveSevenReducibleSignatureSupport

public section

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySevenRegrowth436

open Topology

private theorem sameColor_of_markedIso {P Q : Type} [PartialOrder P] [PartialOrder Q]
    {x : P} {p : Q} (e : Q ≃o P) (marked : e p = x)
    (irreducible : NoSameColorBeat (fun y : P => y = x)) :
    NoSameColorBeat (fun y : Q => y = p) := by
  apply (noSameColorBeat_mark_iff p).mpr
  intro y d hy hd beat
  have away (q : Q) (different : q ≠ p) : e q ≠ x := by
    rw [← marked]
    exact fun same => different (e.injective same)
  apply (noSameColorBeat_mark_iff x).mp irreducible (e y) (e d) (away y hy) (away d hd)
  rcases beat with ⟨step, bound⟩ | ⟨step, bound⟩
  · left
    refine ⟨e.strictMono step, fun z hz => ?_⟩
    obtain ⟨q, rfl⟩ := e.surjective z
    exact e.monotone (bound q (e.lt_iff_lt.mp hz))
  · right
    refine ⟨e.strictMono step, fun z hz => ?_⟩
    obtain ⟨q, rfl⟩ := e.surjective z
    exact e.monotone (bound q (e.lt_iff_lt.mp hz))

private theorem covers_regrowth (slot : Fin 2) {bank : Array Rows} {routes : List AtlasBeatRoute}
    (checked : fastAtlasBeatRouteCheck (parentRows slot, Fin.last 10) bank routes = true)
    (M : MarkedOrder.{0}) [Finite M.Point] (size : Nat.card M.Point = 12)
    {i j : Nat} (profile : HasAtlasProfile M 7 i (slot.val + 4) j)
    (reducible : ¬ NoSameColorBeat (fun z : M.Point => z = M.mark)) :
    ∃ row ∈ bank.toList, ∃ order : StrictOrder 12 row,
      ∃ iso : CategoryOrder order ≃o M.Point, iso (Fin.last 11) = M.mark := by
  obtain ⟨desc, eligible, formed, iso, fixed⟩ := on_original_parent slot M size profile reducible
  obtain ⟨_, row, present, order, toBank, marked⟩ :=
    fastAtlasBeatRouteCheck_sound checked eligible formed
  let labels := toBank.symm.trans iso
  have atMark : labels (Fin.last 11) = M.mark := by
    change iso (toBank.symm (Fin.last 11)) = M.mark
    let oldMark : CategoryOrder formed := (Fin.last 10).castSucc
    have back : toBank.symm (Fin.last 11) = oldMark :=
      toBank.symm_apply_eq.mpr marked.symm
    exact (congrArg (fun point : CategoryOrder formed => iso point) back).trans fixed
  exact ⟨row, Array.mem_def.mp (Array.mem_of_getElem? present), order, labels, atMark⟩

private theorem realizes_regrowth (slot : Fin 2) {bank : Array Rows} {routes : List AtlasBeatRoute}
    (checked : fastAtlasBeatRouteCheck (parentRows slot, Fin.last 10) bank routes = true)
    (eligible : routes.all (fun route =>
      Std.HashSet.contains
        (Std.HashSet.ofList ((markedBeatInsertionDescriptors (parentRows slot) (Fin.last 10)).map beatDescriptorKey))
        (route.lower, route.upper)) = true)
    (hits : (List.range bank.size).all (fun index => (routes.map AtlasBeatRoute.target).contains index) = true)
    {row : Rows} (listed : row ∈ bank.toList) :
    ∃ order : StrictOrder 12 row, HasAtlasProfile (ofRows order (Fin.last 11)) 7 1 (slot.val + 4) 1 ∧
      ¬ NoSameColorBeat (fun z : CategoryOrder order => z = Fin.last 11) := by
  obtain ⟨index, bound, lookup⟩ := Array.mem_iff_getElem.mp (Array.mem_def.mpr listed)
  have reached : index ∈ routes.map AtlasBeatRoute.target :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hits index (List.mem_range.mpr bound))
  obtain ⟨route, routeMem, destination⟩ := List.mem_map.mp reached
  have present : bank[route.target]? = some row :=
    Array.getElem?_eq_some_iff.mpr ⟨destination ▸ bound, by simpa only [destination] using lookup⟩
  have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 route routeMem
  have payload : orderCheck 12 row = true ∧ checkedMarkedPermutation
      (appendDownUp 11 (parentRows slot) ⟨route.lower, route.upper⟩) row
      (Fin.last 10).castSucc (Fin.last 11) route.relabel = true := by
    simpa only [fastRoutePayloadCheck, present, Bool.and_eq_true] using yes
  have keyFound := List.all_eq_true.mp eligible route routeMem
  have descriptorKey : (route.lower, route.upper) ∈
      (markedBeatInsertionDescriptors (parentRows slot) (Fin.last 10)).map beatDescriptorKey :=
    List.contains_iff_mem.mp (by simpa only [Std.HashSet.contains_ofList] using keyFound)
  obtain ⟨desc, allows, descriptor⟩ := List.mem_map.mp descriptorKey
  have descEq : desc = ⟨route.lower, route.upper⟩ := by
    cases desc
    cases descriptor
    rfl
  rw [← descEq] at payload
  obtain ⟨source, inherited⟩ := hasAtlasProfile_of_markedBeatInsertion
    (parentOrder slot) (Fin.last 10) allows (parent_profile slot)
  obtain ⟨formed, dominator, away, beat⟩ :=
    markedBeatInsertionDescriptors_constructs (parentOrder slot) (Fin.last 10) allows
  have form : formed = source := Subsingleton.elim _ _
  subst formed
  let target := orderCheck_sound payload.1
  obtain ⟨iso, marked⟩ := orderIso_of_checkedMarkedPermutation source target payload.2
  letI : Finite (ofRows target (Fin.last 11)).Point := inferInstanceAs (Finite (Fin 12))
  refine ⟨target, inherited.of_orderIso (N := ofRows target (Fin.last 11)) iso marked, ?_⟩
  intro noBeat
  have kept := sameColor_of_markedIso iso marked noBeat
  exact (noSameColorBeat_mark_iff
    (show CategoryOrder source from (Fin.last 10).castSucc)).mp kept
    (Fin.last 11) dominator.castSucc (Ne.symm (Fin.castSucc_ne_last _))
    (fun eq => away (Fin.castSucc_injective 11 eq)) beat

private theorem matching_depth {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    {a i j : Nat} (first : OrderCategoryDepthAt P 2 2 a i)
    (second : OrderCategoryDepthAt P 2 2 a j) : i = j := by
  obtain ⟨_, _, base, hi⟩ := first
  obtain ⟨_, _, other, hj⟩ := second
  have same : base = other := Subsingleton.elim _ _
  exact hi.symm.trans (same.symm ▸ hj)

theorem exact_reducible_twelve_ordinary_seven
    (slot : Fin 2) {bank : Array Rows} {routes : List AtlasBeatRoute}
    (checked : fastAtlasBeatRouteCheck (parentRows slot, Fin.last 10) bank routes = true)
    (eligible : routes.all (fun route =>
      Std.HashSet.contains
        (Std.HashSet.ofList ((markedBeatInsertionDescriptors (parentRows slot) (Fin.last 10)).map beatDescriptorKey))
        (route.lower, route.upper)) = true)
    (hits : (List.range bank.size).all (fun index => (routes.map AtlasBeatRoute.target).contains index) = true)
    (valid : bank.toList.all (orderCheck 12) = true)
    (separated : (bank.toList.map (fun row => cachedRowSignature row (Fin.last 11) 3)).Nodup)
    (M : MarkedOrder.{0}) [Finite M.Point] (size : Nat.card M.Point = 12) {i j : Nat} :
    (HasAtlasProfile M 7 i (slot.val + 4) j ∧ ¬ NoSameColorBeat (fun z : M.Point => z = M.mark)) ↔
      i = 1 ∧ j = 1 ∧
        ∃! row, row ∈ bank.toList ∧ ∃ order : StrictOrder 12 row,
          ∃ iso : CategoryOrder order ≃o M.Point, iso (Fin.last 11) = M.mark := by
  constructor
  · rintro ⟨profile, reducible⟩
    obtain ⟨row, listed, order, iso, fixed⟩ := covers_regrowth slot checked M size profile reducible
    obtain ⟨model, known, _⟩ := realizes_regrowth slot checked eligible hits listed
    have model_eq : model = order := Subsingleton.elim _ _
    subst model
    have realized := known.of_orderIso (N := M) iso fixed
    obtain ⟨_, _, _, first⟩ := profile
    obtain ⟨_, _, _, second⟩ := realized
    classical
    letI : Fintype M.Point := Fintype.ofFinite _
    obtain ⟨_, before, after⟩ := first.holds
    obtain ⟨_, knownBefore, knownAfter⟩ := second.holds
    refine ⟨matching_depth before knownBefore, matching_depth after knownAfter, row,
      ⟨listed, order, iso, fixed⟩, ?_⟩
    rintro other ⟨otherMem, otherOrder, otherIso, otherMark⟩
    let e := otherIso.trans iso.symm
    have fixedE : e (Fin.last 11) = Fin.last 11 := by
      change iso.symm (otherIso (Fin.last 11)) = Fin.last 11
      have equal : otherIso (Fin.last 11) = iso (Fin.last 11) := otherMark.trans fixed.symm
      exact (congrArg (fun point : M.Point => iso.symm point) equal).trans
        (iso.symm_apply_apply (show CategoryOrder order from Fin.last 11))
    apply List.inj_on_of_nodup_map separated otherMem listed
    simp only [cachedRowSignature_eq]
    exact rowRefinementSignature_congr (List.all_eq_true.mp valid other otherMem)
      (List.all_eq_true.mp valid row listed) e fixedE 3
  · rintro ⟨rfl, rfl, row, ⟨listed, order, iso, fixed⟩, _⟩
    obtain ⟨model, profile, reducible⟩ := realizes_regrowth slot checked eligible hits listed
    have same : model = order := Subsingleton.elim _ _
    subst model
    exact ⟨profile.of_orderIso (N := M) iso fixed,
      fun clean => reducible (sameColor_of_markedIso iso fixed clean)⟩

#print axioms exact_reducible_twelve_ordinary_seven

end FiniteTopology.MarkedOrder.TwelveOrdinarySevenRegrowth436
