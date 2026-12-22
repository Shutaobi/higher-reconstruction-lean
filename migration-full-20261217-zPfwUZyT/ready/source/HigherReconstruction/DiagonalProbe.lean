import HigherReconstruction.DiagonalRectBasis
import HigherReconstruction.DiagonalPhiCech

/-!
# Finite-free probes, Koszul comparison on genuine Hom(U,Δ)

A frame is a homogeneous basis with its weights, not a hypothesis on
any Hom cohomology. Probe reduction is proved for all powers at once.
-/

namespace HigherReconstruction.DiagonalRect
noncomputable section
open FormalDiagonalHessian DiagonalCurved DiagonalTower
universe u v w
variable {A : Type u} [CommRing A] {M N : Type v} [AddCommGroup M]
    [Module (Periodic A) M] [Module A M] [IsScalarTower A (Periodic A) M]
    [AddCommGroup N] [Module (Periodic A) N] [Module A N] [IsScalarTower A (Periodic A) N]
    {p : Periodic A} {U : Object A (Periodic A) M p} {V : Object A (Periodic A) N p}

structure Frame (U : Object A (Periodic A) M p) where
  idx : Type
  [finite : Fintype idx]
  b : Module.Basis idx (Periodic A) M
  w : idx → ℤ
  grade : ∀ n, U.part n = DiagonalWeights.vectors b w n

attribute [instance] Frame.finite

variable (a : Frame U) (b : Frame V)

theorem parts (n : ℤ) : homPart U V n = piece a.b a.w b.b b.w n := by
  apply Submodule.ext
  intro f
  change (∀ m x, x ∈ U.part m → f x ∈ V.part (m+n)) ↔
    DiagonalWeights.rect a.b a.w b.b b.w n f
  simp only [a.grade,b.grade]
  exact DiagonalWeights.vector_iff _ _ _ _ n f

def homCoordinates (n : ℤ) : (hom U V).X n ≃ₗ[A] (Slot a.w b.w n → A) :=
  (LinearEquiv.ofEq _ _ (parts a b n)).trans
    (LinearEquiv.ofBijective (extract a.b a.w b.b b.w n)
      ⟨extract_injective _ _ _ _ _,extract_surjective _ _ _ _ _⟩)

def homBasis : Based.{u,v,0} (hom U V) where
  idx n := Slot a.w b.w n
  finite _ := by classical exact Fintype.ofFinite _
  basis n := Module.Basis.ofEquivFun (homCoordinates a b n)

theorem hom_repr (n : ℤ) (f : (hom U V).X n) (ij : Slot a.w b.w n) :
    ((homBasis a b).basis n).repr f ij =
      b.b.repr (f.val (a.b ij.val.2)) ij.val.1 (numerator a.w b.w n ij.val / 2) := by
  exact Module.Basis.ofEquivFun_repr_apply (homCoordinates a b n) f ij

open CompletedDiagonalFormal DiagonalPhi DiagonalEnd
variable {k : Type u} {I : Type w} [Field k] [CharZero k] [Fintype I]
    (F : MvPowerSeries I (Periodic k))

def diagonalFrame : Frame (diagonal F) where
  idx := ExteriorFiniteBasis.Idx (Fintype.card (Option I))
  b := extB k I
  w := DiagonalWeights.weight _
  grade _ := rfl

variable [DecidableEq I] {P : Type (max u w)} [AddCommGroup P] [Module (S k I) P]
    [Module (Coeff k I) P] [IsScalarTower (Coeff k I) (S k I) P]
    (T : Object (Coeff k I) (S k I) P (period * put (difference F))) (t : Frame T)

include t in
theorem probe_cover (r : ℕ) : Cover (toBox (hom T (diagonal F)) r (axes I)) :=
  toBox_cover _ (homBasis t (diagonalFrame F)) r _ axes_nodup

#print axioms homBasis
#print axioms hom_repr
#print axioms diagonalFrame
#print axioms probe_cover
end
end HigherReconstruction.DiagonalRect
