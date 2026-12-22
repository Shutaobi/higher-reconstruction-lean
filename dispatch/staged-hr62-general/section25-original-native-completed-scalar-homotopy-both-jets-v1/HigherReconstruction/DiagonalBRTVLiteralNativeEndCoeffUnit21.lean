import HigherReconstruction.DiagonalBRTVLiteralFixedDegreeScalarDifferential21
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! Coefficient extension of the very same original Upper matrix
cochains. The actual native unit maps to the actual native unit of the
coefficient-refolded label; no route, cycle class or flatness is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper (Ar idP)
universe u v
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] {F : A}

def literalNativeEndCoeff21 (g : A →+* B) (Q : Label F) (n : ℤ) :
    Ar (castProbe Q) (castProbe Q) n →ₛₗ[g]
      Ar (castProbe (literalEntryCoeffLabel21 g Q)) (castProbe (literalEntryCoeffLabel21 g Q)) n := by
  let Q₁ := literalEntryCoeffLabel21 g Q
  let e := equiv (castProbe Q) (castProbe Q) n
  let e₁ := equiv (castProbe Q₁) (castProbe Q₁) n
  let f := literalEntryCoeffSlot21 g Q.down.size Q.down.size n
  exact {
    toFun := fun x => e₁.symm (f (e x))
    map_add' := fun x y => by rw [e.map_add,f.map_add,e₁.symm.map_add]
    map_smul' := fun a x => by
      change e₁.symm (f (e (a • x))) = g a • e₁.symm (f (e x))
      rw [e.map_smul,f.map_smulₛₗ,e₁.symm.map_smul] }

theorem literalNativeEndCoeff_id21 (g : A →+* B) (Q : Label F) :
    literalNativeEndCoeff21 g Q 0 (idP (castProbe Q)) =
      idP (castProbe (literalEntryCoeffLabel21 g Q)) := by
  classical
  let Q₁ := literalEntryCoeffLabel21 g Q
  let e := equiv (castProbe Q) (castProbe Q) 0
  let e₁ := equiv (castProbe Q₁) (castProbe Q₁) 0
  let w := literalEntryCoeffSlot21 g Q.down.size Q.down.size 0 (e (idP (castProbe Q)))
  apply e₁.injective
  change e₁ (e₁.symm w) = e₁ (idP (castProbe Q₁))
  rw [e₁.apply_symm_apply]
  apply Subtype.ext
  change (matrix (idP (castProbe Q))).map g = matrix (idP (castProbe Q₁))
  rw [identity (castProbe Q),identity (castProbe Q₁)]
  ext i j : 1
  change g ((1 : Matrix Q.down.size.idx Q.down.size.idx A) i j) =
    (1 : Matrix Q.down.size.idx Q.down.size.idx B) i j
  by_cases hij : i = j <;> simp [Matrix.one_apply,hij]

#print axioms literalNativeEndCoeff21
#print axioms literalNativeEndCoeff_id21

end HigherReconstruction.PointRecovery.Morita.Z2
end
