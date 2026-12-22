import HigherReconstruction.DiagonalBRTVExactTopSuppliedPushoutProjTransport21

/-! Transport the auxiliary ordinary exact row to the actual
supplied pushout vertex W along its very own same-span iso.
The inclusion is iW and the quotient is the given pushout's
actual desc of (0,q′). Neither exactness on W nor distinguished
triangle data is an assumption here. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice
open CategoryTheory CategoryTheory.Limits

universe u
variable {R A B J S : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup J] [Module R J] [AddCommGroup S] [Module R S]
variable {W : ModuleCat.{u} R}
variable {iW : ModuleCat.of R B ⟶ W} {bW : ModuleCat.of R J ⟶ W}

theorem exactTop_suppliedPushoutBottomExact21
    (top : Slice R A J S) (g : A →ₗ[R] B)
    (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW) :
    Function.Injective iW.hom ∧
      Function.Surjective (exactTop_suppliedPushoutDesc21 top g hW).hom ∧
      ∀ y : W, (exactTop_suppliedPushoutDesc21 top g hW).hom y = 0 ↔
        ∃ x : B, iW.hom x = y := by
  let e := exactTop_auxiliaryToSuppliedIso21 top g hW
  let i₀ := topPushoutIncl21 top g
  let p₀ := topPushoutProj21 top g
  let pW := (exactTop_suppliedPushoutDesc21 top g hW).hom
  obtain ⟨hi,_,hiInv,_,_,hInv⟩ :=
    moduleCatSameSpanPushoutIso_pointwise21 (exactTop_auxiliaryModuleCatPushout21 top g) hW
  have hp (z : TopPushoutQuotient21 top g) : pW (e.hom.hom z) = p₀ z :=
    LinearMap.congr_fun (exactTop_suppliedPushoutProj_compIso21 top g hW) z
  refine ⟨?_,?_,?_⟩
  · intro x y hxy
    have hiₓ : e.inv.hom (iW.hom x) = i₀ x := hiInv x
    have hiᵧ : e.inv.hom (iW.hom y) = i₀ y := hiInv y
    have h₀ : i₀ x = i₀ y :=
      hiₓ.symm.trans ((congrArg (fun w : W => e.inv.hom w) hxy).trans hiᵧ)
    exact topPushoutIncl_injective21 top g h₀
  · intro s₀
    obtain ⟨z,hz⟩ := topPushoutProj_onto21 top g s₀
    exact ⟨e.hom.hom z,(hp z).trans hz⟩
  · intro y
    constructor
    · intro hy
      let z : TopPushoutQuotient21 top g := e.inv.hom y
      have hz : e.hom.hom z = y := hInv y
      have h₀ : p₀ z = 0 := (hp z).symm.trans ((congrArg (fun w : W => pW w) hz).trans hy)
      obtain ⟨x,hx⟩ := (topPushoutProj_exact21 top g z).mp h₀
      have hx₀ : e.hom.hom (i₀ x) = iW.hom x := hi x
      exact ⟨x,hx₀.symm.trans ((congrArg (fun w : TopPushoutQuotient21 top g => e.hom.hom w) hx).trans hz)⟩
    · rintro ⟨x,rfl⟩
      exact (exactTop_suppliedPushoutDesc_legs21 top g hW).1 x

def exactTop_suppliedPushoutBottomSlice21
    (top : Slice R A J S) (g : A →ₗ[R] B)
    (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW) :
    Slice R B (W : Type u) S where
  i := iW.hom
  p := (exactTop_suppliedPushoutDesc21 top g hW).hom
  inj := (exactTop_suppliedPushoutBottomExact21 top g hW).1
  onto := (exactTop_suppliedPushoutBottomExact21 top g hW).2.1
  exactness := (exactTop_suppliedPushoutBottomExact21 top g hW).2.2

theorem exactTop_suppliedPushoutBottomSlice_reads21
    (top : Slice R A J S) (g : A →ₗ[R] B)
    (hW : IsPushout (ModuleCat.ofHom g) (ModuleCat.ofHom top.i) iW bW) :
    (exactTop_suppliedPushoutBottomSlice21 top g hW).i = iW.hom ∧
      (exactTop_suppliedPushoutBottomSlice21 top g hW).p =
        (exactTop_suppliedPushoutDesc21 top g hW).hom ∧
      (∀ z : J, (exactTop_suppliedPushoutBottomSlice21 top g hW).p (bW.hom z) = top.p z) :=
  ⟨rfl,rfl,(exactTop_suppliedPushoutDesc_legs21 top g hW).2⟩

#print axioms exactTop_suppliedPushoutBottomExact21
#print axioms exactTop_suppliedPushoutBottomSlice21
#print axioms exactTop_suppliedPushoutBottomSlice_reads21
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice
end
