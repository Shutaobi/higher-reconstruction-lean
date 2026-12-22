import HigherReconstruction.HHBarCharBiLengthPrimitiveAssembly

/-! The genuine degreewise extension by zero from the previous length
step to the next. It uses the same native top projection; this is not
assumed to commute with the differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)

def retractActualBarLength (n : ℕ) (q : ℤ) :
    ↥(algebraicBarLength D (n+1) q) →ₗ[k] ↥(algebraicBarLength D n q) :=
  LinearMap.codRestrict (algebraicBarLength D n q)
    ((LinearMap.id-projectAlgebraicBarLength D (n+1) q).comp (algebraicBarLength D (n+1) q).subtype)
    (fun x => projectAlgebraicBarLength_remainder D n x.property)

theorem retractActualBarLength_inclusion (n : ℕ) (q : ℤ) (x : algebraicBarLength D n q) :
    retractActualBarLength D n q
      (Submodule.inclusion (algebraicBarLength_le D q (Nat.le_succ n)) x) = x := by
  apply Subtype.ext
  change x.val - projectAlgebraicBarLength D (n+1) q x.val = x.val
  rw [projectAlgebraicBarLength_killsPrevious D n x.property,sub_zero]

theorem retractActualBarLength_zeroOnTop (n : ℕ) (q : ℤ) (x : algebraicBarLength D (n+1) q)
    (hx : x.val.val ∈ exactLengthWords k A (n+1+2)) :
    retractActualBarLength D n q x = 0 := by
  have he : projectAlgebraicBarLength D (n+1) q x.val = x.val :=
    Subtype.ext (lengthPick_fixed hx)
  apply Subtype.ext
  change x.val - projectAlgebraicBarLength D (n+1) q x.val = 0
  rw [he,sub_self]

variable {T : Type*} [AddCommGroup T] [Module k T]

def extendPreviousLengthMap (n : ℕ) (q : ℤ)
    (F : ↥(algebraicBarLength D n q) →ₗ[k] T) :
    ↥(algebraicBarLength D (n+1) q) →ₗ[k] T :=
  F.comp (retractActualBarLength D n q)

theorem extendPreviousLengthMap_inclusion (n : ℕ) (q : ℤ)
    (F : ↥(algebraicBarLength D n q) →ₗ[k] T) (x : algebraicBarLength D n q) :
    extendPreviousLengthMap D n q F
      (Submodule.inclusion (algebraicBarLength_le D q (Nat.le_succ n)) x) = F x :=
  congrArg F (retractActualBarLength_inclusion D n q x)

#print axioms retractActualBarLength_inclusion
#print axioms retractActualBarLength_zeroOnTop
#print axioms extendPreviousLengthMap_inclusion
end HigherReconstruction.Characteristic.DiagonalBar
