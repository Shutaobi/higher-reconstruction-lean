import HigherReconstruction.DiagonalBRTVLiteralTreeCoefficientFactor21
import HigherReconstruction.DiagonalBRTVLiteralMatrixSlot31

/-! Adjoin the coefficients of one specified native graded matrix
to an already chosen countable coefficient field. The same original
matrix indices and the literal inclusion into the larger subfield
are retained. No preservation of a dg equivalence is asserted. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open ContactDescent.Small
universe u v
variable {k : Type u} {I : Type v} [Field k] [Finite I] {F : MvPowerSeries I k}

theorem literalGradeSlot_countableExtension21
    (L : Subfield k) [Countable L] (Q T : Label F) (n : ℤ)
    (x : ((literal (algebraMap k (MvPowerSeries I k)) F).dg.hom Q T).X n) :
    ∃ M : Subfield k, Countable M ∧ L ≤ M ∧
      ∃ inc : L →+* M, M.subtype.comp inc = L.subtype ∧
        ∃ z : Q.down.size.entries T.down.size (MvPowerSeries I M) n,
          z.val.map (MvPowerSeries.map M.subtype) =
            raw (algebraMap k (MvPowerSeries I k)) (q:=Q) (r:=T) (n:=n) x := by
  let ψ := algebraMap k (MvPowerSeries I k)
  have hOld : Cover (fun M : Subfield k => ∀ a : L, (a : k) ∈ M) :=
    Cover.all (P:=fun (a : L) (M : Subfield k) => (a : k) ∈ M)
      (fun a => Cover.value (a : k))
  have hNew := Cover.rectangularMatrix21 (raw ψ (q:=Q) (r:=T) (n:=n) x)
  obtain ⟨M,hM,old,⟨y,read⟩⟩ := (hOld.both hNew).get
  have hLM : L ≤ M := by
    intro a ha
    exact old ⟨a,ha⟩
  let inc : L →+* M :=
    { toFun := fun a => ⟨a.val,old a⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hInc : M.subtype.comp inc = L.subtype := RingHom.ext fun _ => rfl
  have hGrade : y ∈ Q.down.size.entries T.down.size (MvPowerSeries I M) n :=
    LiteralTreeCoefficientFactor21.matrixGrade_of_read21 Q.down.size T.down.size n
      read (literalMatrixToSlot31 ψ Q T n x).property
  exact ⟨M,hM,hLM,inc,hInc,⟨y,hGrade⟩,read⟩

#print axioms literalGradeSlot_countableExtension21
end HigherReconstruction.PointRecovery.Morita.Z2
end
