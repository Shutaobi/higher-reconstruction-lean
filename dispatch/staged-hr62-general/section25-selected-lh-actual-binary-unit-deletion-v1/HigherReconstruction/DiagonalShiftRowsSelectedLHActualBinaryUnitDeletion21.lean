import HigherReconstruction.DiagonalShiftRowsSelectedLHActualBinaryPerturbation21

/-! The two ways of merging a genuine selected unit with its incident
neighbour in the original signed binary row. The identities are on the
actual mixed Hom blocks and their suspended degrees. They do not posit
a global unit for the mixed word space. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap HHBarMap.DGSide
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem selectedLHActualBinaryUnitLeft21 (a : Letter S) :
    selectedLHBinaryPerturbationRows21 S [one S ((inc S).source a),a] =
      Finsupp.single a 1 := by
  rcases a with ⟨⟨i,j⟩,n,a⟩
  let x : (Ch S i j).X n := B S i j n a
  have hx : encode S i j n x = Finsupp.single (pos S i j n a) 1 :=
    encode_atom S i j n a
  have idrow (m : ℤ) (hm : m = n) (e : (0 : ℤ)+n = m) :
      encode S i j m (D.dg.m e (D.dg.id (S.labels.obj i)) x) = encode S i j n x := by
    cases hm
    exact congrArg (fun y => encode S i j _ y) (D.dg.unit x).1
  have b := product S i i j 0 n (D.dg.id (S.labels.obj i)) x
  rw [idrow (0+n) (zero_add n) rfl, one_at S i, hx, Rectifier.pair_single] at b
  change -(raw S [one S i,pos S i j n a]) = Finsupp.single (pos S i j n a) 1
  have s : koszulSign k ((0 : ℤ)-1) = -1 := by
    unfold koszulSign
    rw [if_neg (by decide)]
  rw [b, s, neg_smul, one_smul, neg_neg]

theorem selectedLHActualBinaryUnitRight21 (a : Letter S) :
    selectedLHBinaryPerturbationRows21 S [a,one S ((inc S).target a)] =
      -(koszulSign k (g S a) • Finsupp.single a 1) := by
  rcases a with ⟨⟨i,j⟩,n,a⟩
  let x : (Ch S i j).X n := B S i j n a
  have hx : encode S i j n x = Finsupp.single (pos S i j n a) 1 :=
    encode_atom S i j n a
  have idrow (m : ℤ) (hm : m = n) (e : n+(0 : ℤ) = m) :
      encode S i j m (D.dg.m e x (D.dg.id (S.labels.obj j))) = encode S i j n x := by
    cases hm
    exact congrArg (fun y => encode S i j _ y) (D.dg.unit x).2
  have b := product S i j j n 0 x (D.dg.id (S.labels.obj j))
  rw [idrow (n+0) (add_zero n) rfl, one_at S j, hx, Rectifier.pair_single] at b
  change -(raw S [pos S i j n a,one S j]) =
    -(koszulSign k (n-1) • Finsupp.single (pos S i j n a) 1)
  rw [b]

theorem selectedLHActualBinaryDeleteUnitLeft21 (l r : List (Letter S)) (a : Letter S) :
    insertAt (g S) (selectedLHBinaryPerturbationRows21 S)
      (l,[one S ((inc S).source a),a],r) =
      koszulSign k (degree (g S) l) • word ((l ++ [a]) ++ r) := by
  rw [insertAt, selectedLHActualBinaryUnitLeft21, letter_single, one_smul,
    ← word_append, ← word_append]

theorem selectedLHActualBinaryDeleteUnitRight21 (l r : List (Letter S)) (a : Letter S) :
    insertAt (g S) (selectedLHBinaryPerturbationRows21 S)
      (l,[a,one S ((inc S).target a)],r) =
      -(koszulSign k (degree (g S) l + g S a) • word ((l ++ [a]) ++ r)) := by
  rw [insertAt, selectedLHActualBinaryUnitRight21, map_neg, map_smul, letter_single, one_smul]
  rw [mul_neg, neg_mul, smul_neg, mul_smul_comm, smul_mul_assoc, smul_smul,
    ← BarMarked.koszulSign_add, ← word_append, ← word_append]

/-- Only the two merges containing the marked unit are compared; the
other binary insertions retain the marker. The common slot is literal. -/
theorem selectedLHActualBinaryDeleteInteriorUnitCancel21 (l r : List (Letter S))
    (a b : Letter S) (h : (inc S).target a = (inc S).source b) :
    insertAt (g S) (selectedLHBinaryPerturbationRows21 S)
      (l,[a,one S ((inc S).target a)],b::r) +
    insertAt (g S) (selectedLHBinaryPerturbationRows21 S)
      (l++[a],[one S ((inc S).target a),b],r) = 0 := by
  have L := selectedLHActualBinaryDeleteUnitLeft21 S (l++[a]) r b
  rw [← h] at L
  have e : (l ++ [a]) ++ (b::r) = ((l ++ [a]) ++ [b]) ++ r :=
    (List.append_assoc (l ++ [a]) [b] r).symm
  have d : degree (g S) (l ++ [a]) = degree (g S) l + g S a := by
    rw [degree_append]
    simp [degree]
  rw [selectedLHActualBinaryDeleteUnitRight21, L, e, d, neg_add_cancel]

#print axioms selectedLHActualBinaryUnitLeft21
#print axioms selectedLHActualBinaryUnitRight21
#print axioms selectedLHActualBinaryDeleteUnitLeft21
#print axioms selectedLHActualBinaryDeleteUnitRight21
#print axioms selectedLHActualBinaryDeleteInteriorUnitCancel21
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
