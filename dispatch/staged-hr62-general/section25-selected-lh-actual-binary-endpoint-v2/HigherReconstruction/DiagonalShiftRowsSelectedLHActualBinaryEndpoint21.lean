import HigherReconstruction.DiagonalShiftRowsSelectedLHActualBinaryUnitDeletion21
import HigherReconstruction.HHArityUnary

/-! The full original signed binary insertion on words meeting the
literal incident unit. The formulas are finite word identities before
passing to degenerate support. No global unit and no transfer relation
is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem selectedLHActualBinaryWordCons21 (a b : Letter S) (w : List (Letter S)) :
    selectedLHBinaryPerturbation21 S (word (a::b::w)) =
      letter (selectedLHBinaryPerturbationRows21 S [a,b]) * word w +
        koszulSign k (g S a) • (word [a] * selectedLHBinaryPerturbation21 S (word (b::w))) := by
  let d : List (Letter S) → Letters k (Letter S) := selectedLHBinaryPerturbationRows21 S
  have s0 : koszulSign k (degree (g S) ([] : List (Letter S))) = 1 := by
    simp [degree, koszulSign]
  have lead : ((splits (b::w)).map (fun z => insertAt (g S) d ([],a::z.1,z.2))).sum =
      letter (d [a,b]) * word w := by
    simp only [splits, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    have z : insertAt (g S) d ([],[a],b::w) = 0 := by
      have e : d [a] = 0 := rfl
      simp only [insertAt, e, map_zero, mul_zero, zero_mul, smul_zero]
    rw [z, zero_add]
    cases w with
    | nil =>
        simp only [splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          insertAt, s0, word_nil, one_smul, one_mul]
    | cons c w =>
        simp only [splits, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
        have e : ((splits w).map
            (fun z => insertAt (g S) d ([],a::b::c::z.1,z.2))).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
          have h : d (a::b::c::z.1) = 0 := rfl
          simp only [insertAt, h, map_zero, mul_zero, zero_mul, smul_zero]
        rw [e, add_zero]
        simp only [insertAt, s0, word_nil, one_smul, one_mul]
  have trail (ts : List (ThreePieces (Letter S))) :
      (ts.map (fun z => insertAt (g S) d (a::z.1,z.2.1,z.2.2))).sum =
        koszulSign k (g S a) • (word [a] * (ts.map (insertAt (g S) d)).sum) := by
    induction ts with
    | nil => simp
    | cons z ts ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, mul_add, smul_add]
        congr 1
        simp only [insertAt]
        have e : word (k:=k) (a::z.1) = word [a] * word z.1 := word_append [a] _
        rw [e, show degree (g S) (a::z.1) = g S a + degree (g S) z.1 from rfl,
          BarMarked.koszulSign_add, mul_smul, mul_smul_comm, mul_assoc, mul_assoc, mul_assoc]
  change insertionBar (g S) d (word (a::b::w)) =
    letter (d [a,b]) * word w +
      koszulSign k (g S a) • (word [a] * insertionBar (g S) d (word (b::w)))
  rw [insertionBar_word (g S) d (a::b::w), HHArityCone.Word.sites_cons, List.map_append,
    List.sum_append, List.map_map, List.map_map, insertionBar_word (g S) d (b::w)]
  exact congrArg₂ (· + ·) lead (trail (insertionSites (b::w)))

theorem selectedLHActualBinaryWordLeftUnit21 (a : Letter S) (w : List (Letter S)) :
    selectedLHBinaryPerturbation21 S (word (one S ((inc S).source a)::a::w)) =
      word (a::w) - word [one S ((inc S).source a)] * selectedLHBinaryPerturbation21 S (word (a::w)) := by
  have s : koszulSign k (g S (one S ((inc S).source a))) = -1 := by
    change koszulSign k ((0 : ℤ)-1) = -1
    unfold koszulSign
    rw [if_neg (by decide)]
  rw [selectedLHActualBinaryWordCons21, selectedLHActualBinaryUnitLeft21, letter_single, one_smul,
    ← word_append, List.singleton_append, s, neg_one_smul, sub_eq_add_neg]

theorem selectedLHActualBinaryWordRightUnit21 (l : List (Letter S)) (a : Letter S) :
    selectedLHBinaryPerturbation21 S (word ((l++[a])++[one S ((inc S).target a)])) =
      selectedLHBinaryPerturbation21 S (word (l++[a])) * word [one S ((inc S).target a)] -
        koszulSign k (degree (g S) (l++[a])) • word (l++[a]) := by
  let e := one S ((inc S).target a)
  change selectedLHBinaryPerturbation21 S (word ((l++[a])++[e])) =
    selectedLHBinaryPerturbation21 S (word (l++[a])) * word [e] -
      koszulSign k (degree (g S) (l++[a])) • word (l++[a])
  induction l with
  | nil =>
      change selectedLHBinaryPerturbation21 S (word [a,e]) =
        selectedLHBinaryPerturbation21 S (word [a]) * word [e] -
          koszulSign k (degree (g S) [a]) • word [a]
      have q : selectedLHBinaryPerturbationRows21 S [a,e] =
          -(koszulSign k (g S a) • Finsupp.single a 1) := selectedLHActualBinaryUnitRight21 S a
      have h : degree (g S) [a] = g S a := by simp [degree]
      rw [selectedLHActualBinaryWordCons21, q, selectedLHBinaryPerturbation_single21 S e,
        selectedLHBinaryPerturbation_single21 S a, h, map_neg, map_smul, letter_single, one_smul,
        word_nil, mul_one, mul_zero, smul_zero, add_zero, zero_mul, zero_sub]
  | cons b l ih =>
      simp only [List.cons_append]
      generalize hz : l++[a] = v at ih ⊢
      cases v with
      | nil => simp at hz
      | cons c v =>
          simp only [List.cons_append] at ih ⊢
          have ew : word (k:=k) (v++[e]) = word v * word [e] := word_append v [e]
          have dg : degree (g S) (b::c::v) = g S b + degree (g S) (c::v) := rfl
          have ww : word (k:=k) (b::c::v) = word [b] * word (c::v) := word_append [b] _
          rw [selectedLHActualBinaryWordCons21 S b c (v++[e]), selectedLHActualBinaryWordCons21 S b c v,
            ih, ew, dg, BarMarked.koszulSign_add, ww]
          simp only [mul_sub, smul_sub, add_mul, smul_mul_assoc, mul_smul_comm,
            smul_smul, mul_assoc, add_sub_assoc]

#print axioms selectedLHActualBinaryWordCons21
#print axioms selectedLHActualBinaryWordLeftUnit21
#print axioms selectedLHActualBinaryWordRightUnit21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
