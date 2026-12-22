import HigherReconstruction.DiagonalBRTVNativeKoszulDerivedFunctor31
import HigherReconstruction.DiagonalBRTVNativeHomotopyIffDelta31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyQuotient31

/-! Recovery of genuine R-linear maps (including the degree −1
homotopy) between the *specific* restricted ordinary bounded complexes.
Surjectivity of the original π, together with the actual signed δ
identification, proves exactly the ordinary homotopy equivalence.
This is not a statement about arbitrary K objects or derived roofs. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
open BoundedCoh.NativeHomotopy (NativeHomotopic)
open BoundedCoh.NativeMinus (nativeHomotopy_iff_delta31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {A B : BoundedCoh R}

def recoverNativeHomogeneous31 {q : ℤ}
    (η : Homogeneous (restrictNativeBounded31 s A) (restrictNativeBounded31 s B) q) :
    Homogeneous A B q :=
  fun i => recoverNativeMap31 s (M:=A.cochain.X i) (N:=B.cochain.X (target i q)) (η i)

theorem restrictNative_recovered_homogeneous31 {q : ℤ}
    (η : Homogeneous (restrictNativeBounded31 s A) (restrictNativeBounded31 s B) q) :
    restrictNativeHomogeneous31 s (recoverNativeHomogeneous31 s η) = η := by
  funext i
  apply LinearMap.ext
  intro x
  rfl

def recoverNativeKoszulHom31 (f : nativeKoszulObj31 s A ⟶ nativeKoszulObj31 s B) : A ⟶ B :=
  ⟨fun i => recoverNativeMap31 s (M:=A.cochain.X i) (N:=B.cochain.X (i+1)) (f.val.app i),
    fun i x => f.val.comm i x⟩

theorem nativeKoszul_recovered_hom31 (f : nativeKoszulObj31 s A ⟶ nativeKoszulObj31 s B) :
    nativeKoszulHom31 s (recoverNativeKoszulHom31 s f) = f := by
  apply KoszulBounded31.hom_ext31
  intro i x
  rfl

theorem nativeKoszul_homotopy_on_restricted_iff31 (f g : A ⟶ B) :
    KoszulBounded31.nativeKoszulHomotopyRel31 F (nativeKoszulHom31 s f) (nativeKoszulHom31 s g) ↔
      NativeHomotopic (A:=A) (B:=B) f g := by
  constructor
  · rintro ⟨η,hD,_⟩
    let τ := recoverNativeHomogeneous31 s η
    have hτ : restrictNativeHomogeneous31 s τ = η := restrictNative_recovered_homogeneous31 s η
    refine (nativeHomotopy_iff_delta31 f g).mpr ⟨τ,?_⟩
    funext i
    apply LinearMap.ext
    intro x
    let x' : (restrictNativeBounded31 s A).cochain.X i := x
    have h₀ : delta (-1) τ i x = delta (-1) (restrictNativeHomogeneous31 s τ) i x' :=
      LinearMap.congr_fun (congrFun (restrictNativeHomogeneous_delta31 s (-1) τ) i) x'
    have h₁ : delta (-1) τ i x = delta (-1) η i x' :=
      h₀.trans (congrArg (fun z : Homogeneous (restrictNativeBounded31 s A) (restrictNativeBounded31 s B) (-1) =>
        delta (-1) z i x') hτ)
    exact h₁.trans (hD i x')
  · intro h
    obtain ⟨τ,hτ⟩ := (nativeHomotopy_iff_delta31 f g).mp h
    refine ⟨restrictNativeHomogeneous31 s τ,?_,?_⟩
    · intro i x
      let x' : A.cochain.X i := x
      have h₀ : delta (-1) τ i x' = delta (-1) (restrictNativeHomogeneous31 s τ) i x :=
        LinearMap.congr_fun (congrFun (restrictNativeHomogeneous_delta31 s (-1) τ) i) x
      exact h₀.symm.trans (LinearMap.congr_fun (congrFun hτ i) x')
    · intro i x
      change restrictNativeHomogeneous31 s τ (target i (-1)) 0 =
        -(0 : (restrictNativeBounded31 s B).cochain.X (target (target i (-1)) (-1)))
      simp

#print axioms restrictNative_recovered_homogeneous31
#print axioms nativeKoszul_recovered_hom31
#print axioms nativeKoszul_homotopy_on_restricted_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
