import HigherReconstruction.DiagonalBRTVActualKoszulStrictKernel31
import HigherReconstruction.DiagonalBRTVActualKoszulProd31
import HigherReconstruction.DiagonalBRTVActualKoszulPullbackQuasi31

/-! A concrete finite strict K pullback is the existing actual kernel
of the difference on the existing actual binary product. The two
projection maps and the commuting square are literal on the two
terms, and pullback preserves the true surjective quasi denominator. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower CategoryTheory
open BoundedCoh (target)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B C : KoszulBounded31 F}

def nativeKoszulSubMap31 (f g : A ⟶ C) : A ⟶ C :=
  ⟨⟨fun i => f.val.app i - g.val.app i,fun i x => by
      change C.base.cochain.d i (f.val.app i x-g.val.app i x) =
        f.val.app (i+1) (A.base.cochain.d i x)-g.val.app (i+1) (A.base.cochain.d i x)
      rw [map_sub,f.val.comm,g.val.comm]⟩,
    fun i x => by
      change f.val.app (target i (-1)) (A.action.h i x)-g.val.app (target i (-1)) (A.action.h i x) =
        C.action.h i (f.val.app i x-g.val.app i x)
      rw [map_sub,f.property,g.property]⟩

variable (f : A ⟶ C) (s : B ⟶ C)

def nativeKoszulPullbackDiff31 : nativeKoszulProd31 A B ⟶ C :=
  nativeKoszulSubMap31 (nativeKoszulProd_fst31 A B ≫ f) (nativeKoszulProd_snd31 A B ≫ s)

variable [IsNoetherianRing (P k I)]

def nativeKoszulStrictPullback31 : KoszulBounded31 F :=
  actualKoszulStrictKernel31 (nativeKoszulPullbackDiff31 f s)

def nativeKoszulStrictPullback_left31 : nativeKoszulStrictPullback31 f s ⟶ A :=
  actualKoszulStrictKernelIn31 (nativeKoszulPullbackDiff31 f s) ≫ nativeKoszulProd_fst31 A B

def nativeKoszulStrictPullback_right31 : nativeKoszulStrictPullback31 f s ⟶ B :=
  actualKoszulStrictKernelIn31 (nativeKoszulPullbackDiff31 f s) ≫ nativeKoszulProd_snd31 A B

theorem nativeKoszulStrictPullback_comm31 :
    nativeKoszulStrictPullback_left31 f s ≫ f = nativeKoszulStrictPullback_right31 f s ≫ s := by
  apply hom_ext31
  intro i x
  change f.val.app i x.val.1 = s.val.app i x.val.2
  exact sub_eq_zero.mp x.property

theorem nativeKoszulStrictPullback_pair31 (i : ℤ) (x : A.base.cochain.X i) (y : B.base.cochain.X i)
    (h : f.val.app i x = s.val.app i y) :
    ∃ w : (nativeKoszulStrictPullback31 f s).base.cochain.X i,
      (nativeKoszulStrictPullback_left31 f s).val.app i w=x ∧
      (nativeKoszulStrictPullback_right31 f s).val.app i w=y := by
  have h0 : (nativeKoszulPullbackDiff31 f s).val.app i (x,y) = 0 := sub_eq_zero.mpr h
  exact ⟨⟨(x,y),h0⟩,rfl,rfl⟩

theorem nativeKoszulStrictPullback_sep31 (i : ℤ) (w z : (nativeKoszulStrictPullback31 f s).base.cochain.X i)
    (h₀ : (nativeKoszulStrictPullback_left31 f s).val.app i w =
      (nativeKoszulStrictPullback_left31 f s).val.app i z)
    (h₁ : (nativeKoszulStrictPullback_right31 f s).val.app i w =
      (nativeKoszulStrictPullback_right31 f s).val.app i z) : w=z :=
  Subtype.ext (Prod.ext h₀ h₁)

theorem nativeKoszulStrictPullback_surj31 (hs : ∀ i, Function.Surjective (s.val.app i)) (i : ℤ) :
    Function.Surjective ((nativeKoszulStrictPullback_left31 f s).val.app i) :=
  nativeKoszul_pullback_surj31 f s _ _ (nativeKoszulStrictPullback_pair31 f s) hs i

theorem nativeKoszulStrictPullback_quasi31 (hs : ∀ i, Function.Surjective (s.val.app i))
    (hqs : quasi31 F s) : quasi31 F (nativeKoszulStrictPullback_left31 f s) :=
  nativeKoszul_pullback_quasi31 f s _ _ (nativeKoszulStrictPullback_comm31 f s)
    (nativeKoszulStrictPullback_pair31 f s) (nativeKoszulStrictPullback_sep31 f s) hs hqs

#print axioms nativeKoszulStrictPullback_comm31
#print axioms nativeKoszulStrictPullback_pair31
#print axioms nativeKoszulStrictPullback_sep31
#print axioms nativeKoszulStrictPullback_surj31
#print axioms nativeKoszulStrictPullback_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
