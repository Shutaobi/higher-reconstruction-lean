import HigherReconstruction.DiagonalBRTVFoldPartReducedMap31
import Mathlib.Algebra.Module.Projective

/-! Covectors on the actual reduced rows lift to the same ambient free
Fold parts and ambient covectors reduce through the very same π. This
uses the literal Fold basis and the exact principal kernel of the row
reduction, not a replacement dual module. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalOrdinary
open PointRecovery PointRecovery.Morita DiagonalRight Axis.MatrixBar.FirstJet
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (U : Probe (P k I) (curvature F))

private theorem foldReducedCovector_reduce_add31 (n : ℤ) (x y : U.obj.part n) :
    foldPartReduce31 s U n (x+y) = foldPartReduce31 s U n x + foldPartReduce31 s U n y :=
  funext (fun i => foldPartReduce31_add s U n x y i)

private theorem foldReducedCovector_reduce_smul31 (n : ℤ) (c : P k I) (x : U.obj.part n) :
    foldPartReduce31 s U n (c • x) = s.π c • foldPartReduce31 s U n x := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  exact foldPartReduce31_smul s U n c x i

private def foldReducedCovectorAsAmbientLinear31 (n : ℤ) (g : (Fold.Row U n → R) →ₗ[R] R) :
    letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
    U.obj.part n →ₗ[P k I] R := by
  letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
  exact {
    toFun x := g (foldPartReduce31 s U n x)
    map_add' x y := by
      change g (foldPartReduce31 s U n (x+y)) =
        g (foldPartReduce31 s U n x) + g (foldPartReduce31 s U n y)
      rw [foldReducedCovector_reduce_add31 s U n,map_add]
    map_smul' c x := by
      change g (foldPartReduce31 s U n (c • x)) = s.π c • g (foldPartReduce31 s U n x)
      rw [foldReducedCovector_reduce_smul31 s U n,map_smul] }

theorem foldReducedCovector_liftAmbient31 (n : ℤ) (g : (Fold.Row U n → R) →ₗ[R] R) :
    ∃ b : U.obj.part n →ₗ[P k I] P k I, ∀ x, s.π (b x) = g (foldPartReduce31 s U n x) := by
  letI : Algebra (P k I) R := s.π.toRingHom.toAlgebra
  letI : Module.Free (P k I) (U.obj.part n) := Module.Free.of_basis (Fold.basis U n)
  let q : P k I →ₗ[P k I] R := Algebra.linearMap (P k I) R
  have hq : Function.Surjective q := s.onto
  obtain ⟨b,hb⟩ := Module.projective_lifting_property q (foldReducedCovectorAsAmbientLinear31 s U n g) hq
  exact ⟨b, fun x => congrArg (fun t : U.obj.part n →ₗ[P k I] R => t x) hb⟩

private def foldReducedCovectorFun31 (n : ℤ) (b : U.obj.part n →ₗ[P k I] P k I)
    (y : Fold.Row U n → R) : R :=
  s.π (b ((foldPartReduce31_onto s U n y).choose))

private theorem foldReducedCovectorFun_read31 (n : ℤ) (b : U.obj.part n →ₗ[P k I] P k I)
    (x : U.obj.part n) :
    foldReducedCovectorFun31 s U n b (foldPartReduce31 s U n x) = s.π (b x) := by
  let z := (foldPartReduce31_onto s U n (foldPartReduce31 s U n x)).choose
  have hz : foldPartReduce31 s U n z = foldPartReduce31 s U n x :=
    (foldPartReduce31_onto s U n (foldPartReduce31 s U n x)).choose_spec
  obtain ⟨a,ha⟩ := (foldPartReduce31_eq_iff s U n z x).mp hz
  change s.π (b z) = s.π (b x)
  apply sub_eq_zero.mp
  rw [← map_sub,← map_sub,← ha,map_smul,smul_eq_mul,map_mul,s.kill,zero_mul]

def foldReducedCovector31 (n : ℤ) (b : U.obj.part n →ₗ[P k I] P k I) :
    (Fold.Row U n → R) →ₗ[R] R where
  toFun := foldReducedCovectorFun31 s U n b
  map_add' x y := by
    obtain ⟨a,rfl⟩ := foldPartReduce31_onto s U n x
    obtain ⟨a',rfl⟩ := foldPartReduce31_onto s U n y
    change foldReducedCovectorFun31 s U n b (foldPartReduce31 s U n a + foldPartReduce31 s U n a') =
      foldReducedCovectorFun31 s U n b (foldPartReduce31 s U n a) +
        foldReducedCovectorFun31 s U n b (foldPartReduce31 s U n a')
    rw [← foldReducedCovector_reduce_add31 s U n,foldReducedCovectorFun_read31,
      foldReducedCovectorFun_read31,foldReducedCovectorFun_read31,map_add,map_add]
  map_smul' r x := by
    obtain ⟨a,rfl⟩ := foldPartReduce31_onto s U n x
    obtain ⟨c,rfl⟩ := s.onto r
    change foldReducedCovectorFun31 s U n b (s.π c • foldPartReduce31 s U n a) =
      s.π c • foldReducedCovectorFun31 s U n b (foldPartReduce31 s U n a)
    rw [← foldReducedCovector_reduce_smul31 s U n,foldReducedCovectorFun_read31,
      foldReducedCovectorFun_read31]
    simp only [map_smul,smul_eq_mul,map_mul]

theorem foldReducedCovector_read31 (n : ℤ) (b : U.obj.part n →ₗ[P k I] P k I)
    (x : U.obj.part n) :
    foldReducedCovector31 s U n b (foldPartReduce31 s U n x) = s.π (b x) :=
  foldReducedCovectorFun_read31 s U n b x

#print axioms foldReducedCovector_liftAmbient31
#print axioms foldReducedCovector31
#print axioms foldReducedCovector_read31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
