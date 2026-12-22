import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.TrivSqZeroExt

/-! A first jet along an actual ring-valued polynomial point:
the residue is the original point and the nilpotent coefficient
depends linearly on scaling the increments. This uses the
literal square-zero ring, not a symbolic derivative oracle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v w
variable {K : Type u} {A : Type v} {J : Type w} [CommRing K] [CommRing A]

def actualMvJet (g : MvPolynomial J K →+* A) (d : J → A) :
    MvPolynomial J K →+* TrivSqZeroExt A A :=
  MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom A A).comp (g.comp MvPolynomial.C))
    (fun j => (g (MvPolynomial.X j), d j))

theorem actualMvJet_C (g : MvPolynomial J K →+* A) (d : J → A) (a : K) :
    actualMvJet g d (MvPolynomial.C a) = TrivSqZeroExt.inl (g (MvPolynomial.C a)) :=
  by simp only [actualMvJet, MvPolynomial.eval₂Hom_C]; rfl

theorem actualMvJet_X (g : MvPolynomial J K →+* A) (d : J → A) (j : J) :
    actualMvJet g d (MvPolynomial.X j) = (g (MvPolynomial.X j), d j) :=
  by simp only [actualMvJet, MvPolynomial.eval₂Hom_X']

theorem actualMvJet_fst (g : MvPolynomial J K →+* A) (d : J → A) (z : MvPolynomial J K) :
    (actualMvJet g d z).fst = g z := by
  let f : MvPolynomial J K →+* A :=
    (TrivSqZeroExt.fstHom A A A).toRingHom.comp (actualMvJet g d)
  have h : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (actualMvJet g d (MvPolynomial.C c)).fst = g (MvPolynomial.C c)
      rw [actualMvJet_C, TrivSqZeroExt.fst_inl]
    · intro j
      change (actualMvJet g d (MvPolynomial.X j)).fst = g (MvPolynomial.X j)
      rw [actualMvJet_X, TrivSqZeroExt.fst_mk]
  exact RingHom.congr_fun h z

theorem actualMvJet_snd_scale (g : MvPolynomial J K →+* A) (d : J → A) (c : A)
    (z : MvPolynomial J K) :
    (actualMvJet g (fun j => c * d j) z).snd = c * (actualMvJet g d z).snd := by
  let e : TrivSqZeroExt A A →ₐ[A] TrivSqZeroExt A A :=
    TrivSqZeroExt.map (c • (LinearMap.id : A →ₗ[A] A))
  have h : e.toRingHom.comp (actualMvJet g d) = actualMvJet g (fun j => c * d j) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change e (actualMvJet g d (MvPolynomial.C a)) = actualMvJet g _ (MvPolynomial.C a)
      rw [actualMvJet_C, actualMvJet_C]
      exact TrivSqZeroExt.map_inl _ _
    · intro j
      change e (actualMvJet g d (MvPolynomial.X j)) = actualMvJet g _ (MvPolynomial.X j)
      rw [actualMvJet_X, actualMvJet_X]
      exact TrivSqZeroExt.ext (TrivSqZeroExt.fst_map _ _) (TrivSqZeroExt.snd_map _ _)
  calc
    _ = (e (actualMvJet g d z)).snd :=
      congrArg TrivSqZeroExt.snd (RingHom.congr_fun h z).symm
    _ = _ := TrivSqZeroExt.snd_map _ _

theorem actualJet_snd_mul {x y : TrivSqZeroExt A A} :
    (x * y).snd = x.fst * y.snd + y.fst * x.snd := by
  simp only [TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul]

#print axioms actualMvJet
#print axioms actualMvJet_C
#print axioms actualMvJet_X
#print axioms actualMvJet_fst
#print axioms actualMvJet_snd_scale
#print axioms actualJet_snd_mul
end HigherReconstruction.D5ActualAffine
end
