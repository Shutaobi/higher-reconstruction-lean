import HigherReconstruction.MHPath
import HigherReconstruction.JTSource

/-!
# The two signed presentations of h-adjoined words coincide degree by degree
-/
noncomputable section
namespace HigherReconstruction.PCDual.Handoff
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.HHPrimitive
open HigherReconstruction.PeifferBar
open HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.HHBarMap.DGSide
open Ordinary GZ.Jacobi
open scoped Classical
universe u
variable {k : Type u} [Field k] {S T U : DG k}

open Joint HAdjoin

variable {R : Type u} [Ring R] [Algebra k R]
  {P Q : ℤ → Submodule k R} (d : R →ₗ[k] R)

def changeGrade (h : P = Q) : StrictDG P d Q d where
  alg := AlgHom.id _ _
  grade := by intro i a ha;rw [←h];exact ha
  chain := fun _ => rfl

theorem changeGrade_quasi (h : P = Q) : (changeGrade d h).QuasiIso := by
  subst Q
  exact StrictDG.quasi_ident _ _

variable (X : HAdjoin.Data k R)

theorem grade_eq : (obj (Source.dg X)).W = (full X).W := by
  change Source.part X = X.signedPiece
  funext i
  rcases le_or_gt i 0 with hi|hi
  · rw [Source.part,if_pos hi,X.signed_nonpos hi,show (-i).toNat=i.natAbs from by omega]
  · rw [Source.part,if_neg (not_le.mpr hi),X.signed_pos hi]

def anchor : COS.Edge (obj (Source.dg X)) (full X) :=
  ⟨changeGrade X.d (grade_eq X),changeGrade_quasi X.d (grade_eq X)⟩

def labels : Coh.H (Source.dg X) ≃ₗ[k] X.words.fragment.H0 :=
  ((coho (Source.dg X) 0).trans ((anchor X).equiv 0)).trans (fullH0 X)

theorem labels_mk (z : Coh.Z (Source.dg X)) :
    labels X (Coh.classOf (Source.dg X) z) = aug X z.val := by
  let a : At.cycles (full X).W (full X).d 0 :=
    (anchor X).f.cycles 0 (Windows.cycles (good (Source.dg X)) (Source.dg X).direct 0 z)
  exact fullH0_mk X a

#print axioms grade_eq
#print axioms anchor
#print axioms labels_mk
end HigherReconstruction.PCDual.Handoff
