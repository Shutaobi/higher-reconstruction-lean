import HigherReconstruction.DiagonalSelectedObjectwise
import HigherReconstruction.KRShiftRows
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows
open ContactDescent.Small ContactDescent.Small.SelectedCells BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v
variable {k : Type u} [Field k] {D : Category.{u,u,v} k} {E T : D.Obj}
  (S : ShiftRows D E T)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 170000

private theorem eval_single₂ {B : Type*} (m : Ops k B) (a b : B) :
    evaluate m [] [Finsupp.single a 1,Finsupp.single b 1] = m [a,b] := by
  simp only [evaluate,Finsupp.linearCombination_single,one_smul]
  rfl

private theorem row_basis (i j : Slot.{u}) (n : ℤ) (a : S.rankIdx i j n) :
    S.row i j n (S.basis i j n a) = Finsupp.single (S.place i j n a) 1 := by
  rw [row,Module.Basis.repr_self,Finsupp.embDomain_single]

theorem binary_units (m : Ops k S.labels.Label) (b : S.Binary m) :
    (∀ a, m [S.unitLabel (S.matrixIncidence.source a),a] = Finsupp.single a (-1)) ∧
    (∀ a, m [a,S.unitLabel (S.matrixIncidence.target a)] =
      Finsupp.single a (koszulSign k (S.labels.degree a))) := by
  constructor
  · rintro ⟨⟨j,i⟩,n,a⟩
    let x := S.basis i j n a
    have h := b i i j 0 n n (zero_add n) (D.dg.ident (S.labels.obj i)) x
    rw [(Table.unitH x).1,S.unit_at,S.row_basis i j n a,eval_single₂] at h
    change m [S.unitLabel i,S.place i j n a] = Finsupp.single (S.place i j n a) (-1)
    rw [h]
    simp [koszulSign]
  · rintro ⟨⟨j,i⟩,n,a⟩
    let x := S.basis i j n a
    have h := b i j j n 0 n (add_zero n) x (D.dg.ident (S.labels.obj j))
    rw [(Table.unitH x).2,S.unit_at,S.row_basis i j n a,eval_single₂] at h
    change m [S.place i j n a,S.unitLabel j] = Finsupp.single (S.place i j n a) (koszulSign k (n-1))
    rw [h]
    simp [Finsupp.smul_single]

theorem strict_objectwise (m : Ops k S.labels.Label)
    (h : ContactDescent.Small.Minimal S.labels.degree m) (binary : S.Binary m)
    (incidence : ∀ {w x y}, S.matrixIncidence.Path x y w → ∀ a ∈ (m w).support,
      S.matrixIncidence.source a = x ∧ S.matrixIncidence.target a = y)
    (off : ∀ w, (¬ ∃ x y, S.matrixIncidence.Path x y w) → m w = 0)
    (strictHigher : ∀ w, (∃ x, S.unitLabel x ∈ w) → w.length ≠ 2 → m w = 0) :
    Objectwise S.matrixIncidence S.labels.degree S.unitLabel m := by
  have z := S.binary_units m binary
  exact ⟨h,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun p => incidence p,off,z.1,z.2,strictHigher⟩

#print axioms binary_units
#print axioms strict_objectwise
end HigherReconstruction.PointRecovery.Morita.ShiftRows
end
