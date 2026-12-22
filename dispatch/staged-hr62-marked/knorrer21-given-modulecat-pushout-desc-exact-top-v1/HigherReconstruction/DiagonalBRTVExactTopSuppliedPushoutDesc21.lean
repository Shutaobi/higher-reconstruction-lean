import HigherReconstruction.FASequence
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.CommSq

/-! For the actual supplied ModuleCat pushout along the chosen
top inclusion, the cocone (0,q′) is typed by the *one* exact
top row. Its ordinary descent keeps both supplied legs. This
does not assert exactness of the lower row or identify Dist. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice
open CategoryTheory

universe u
variable {R A B J S : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup J] [Module R J] [AddCommGroup S] [Module R S]

theorem exactTop_moduleCatDescSquare21
    (top : Slice R A J S) (g : A →ₗ[R] B) :
    ModuleCat.ofHom g ≫ ModuleCat.ofHom (0 : B →ₗ[R] S) =
      ModuleCat.ofHom top.i ≫ ModuleCat.ofHom top.p := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change 0 = top.p (top.i x)
  exact (top.zero x).symm

variable {W : ModuleCat.{u} R}
variable {iW : ModuleCat.of R B ⟶ W} {bW : ModuleCat.of R J ⟶ W}

def exactTop_suppliedPushoutDesc21
    (top : Slice R A J S) (g : A →ₗ[R] B)
    (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW) :
    W ⟶ ModuleCat.of R S :=
  hW.desc (ModuleCat.ofHom (0 : B →ₗ[R] S)) (ModuleCat.ofHom top.p)
    (exactTop_moduleCatDescSquare21 top g)

theorem exactTop_suppliedPushoutDesc_legs21
    (top : Slice R A J S) (g : A →ₗ[R] B)
    (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW) :
    (∀ y, (exactTop_suppliedPushoutDesc21 top g hW).hom (iW.hom y) = 0) ∧
      (∀ z, (exactTop_suppliedPushoutDesc21 top g hW).hom (bW.hom z) = top.p z) := by
  have hl := hW.inl_desc (ModuleCat.ofHom (0 : B →ₗ[R] S)) (ModuleCat.ofHom top.p)
    (exactTop_moduleCatDescSquare21 top g)
  have hr := hW.inr_desc (ModuleCat.ofHom (0 : B →ₗ[R] S)) (ModuleCat.ofHom top.p)
    (exactTop_moduleCatDescSquare21 top g)
  exact ⟨fun y => congrArg (fun f : ModuleCat.of R B ⟶ ModuleCat.of R S => f.hom y) hl,
    fun z => congrArg (fun f : ModuleCat.of R J ⟶ ModuleCat.of R S => f.hom z) hr⟩

#print axioms exactTop_moduleCatDescSquare21
#print axioms exactTop_suppliedPushoutDesc21
#print axioms exactTop_suppliedPushoutDesc_legs21
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice
end
