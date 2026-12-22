import HigherReconstruction.PeifferBoothNativeRightCochainCut31

/-! Genuine homogeneous right-linear chain maps between the same native
complexes. Their cut is the actual componentwise restriction. Identity,
composition and the differential equation are preserved exactly. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
universe u

variable {Λ : Type u} [Ring Λ]

structure NativeRightChain31 (D E : NativeRightCochain31 Λ) where
  app : ∀ n, D.X n →ₗ[Λᵐᵒᵖ] E.X n
  comm : ∀ n x, E.d n (app n x) = app (n+1) (D.d n x)

def nativeRightChainId31 (D : NativeRightCochain31 Λ) : NativeRightChain31 D D where
  app _ := LinearMap.id
  comm _ _ := rfl

def nativeRightChainComp31 {D E F : NativeRightCochain31 Λ}
    (g : NativeRightChain31 E F) (f : NativeRightChain31 D E) :
    NativeRightChain31 D F where
  app n := (g.app n).comp (f.app n)
  comm n x := by simp only [LinearMap.comp_apply, g.comm, f.comm]

variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]
  (C : Corner T G) {D E F : NativeRightCochain31 (Module.End T G)}

def nativeRightChainCut31 (f : NativeRightChain31 D E) :
    DiagonalTower.Chain (C.nativeRightCochainCut31 D) (C.nativeRightCochainCut31 E) where
  app n := C.nativeRightCutMap31 (f.app n)
  comm n x := by
    apply Subtype.ext
    change E.d n (f.app n x.val) = f.app (n+1) (D.d n x.val)
    exact f.comm n x.val

theorem nativeRightChainCut_app_val31 (f : NativeRightChain31 D E) (n : ℤ)
    (x : C.NativeRightCut31 (D.X n)) :
    ((C.nativeRightChainCut31 f).app n x).val = f.app n x.val :=
  C.nativeRightCutMap_val31 (f.app n) x

private theorem nativeRightCut_chainExt31 {A B : DiagonalTower.Cochain.{u,u} T}
    {f g : DiagonalTower.Chain A B}
    (h : ∀ n (x : A.X n), f.app n x = g.app n x) : f = g := by
  have ha : f.app = g.app := funext fun n => LinearMap.ext (h n)
  cases f with
  | mk fa fc =>
    cases g with
    | mk ga gc =>
      change fa = ga at ha
      subst ga
      rfl

theorem nativeRightChainCut_id31 (D : NativeRightCochain31 (Module.End T G)) :
    C.nativeRightChainCut31 (nativeRightChainId31 D) =
      DiagonalTower.Chain.id (C.nativeRightCochainCut31 D) := by
  apply nativeRightCut_chainExt31
  intro n x
  exact Subtype.ext rfl

theorem nativeRightChainCut_comp31
    (g : NativeRightChain31 E F) (f : NativeRightChain31 D E) :
    C.nativeRightChainCut31 (nativeRightChainComp31 g f) =
      DiagonalTower.Chain.comp (C.nativeRightChainCut31 g) (C.nativeRightChainCut31 f) := by
  apply nativeRightCut_chainExt31
  intro n x
  exact Subtype.ext rfl

#print axioms nativeRightChainCut31
#print axioms nativeRightChainCut_app_val31
#print axioms nativeRightChainCut_id31
#print axioms nativeRightChainCut_comp31
end HigherReconstruction.FiniteQuotient.Corner
