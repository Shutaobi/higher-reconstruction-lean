import HigherReconstruction.DiagonalBRTVSYStalkHZeroIngress
import HigherReconstruction.DiagonalBRTVSYStalkStalkComplex

/-! The degree-zero part of the first, non-singular Chen--Wang Yoneda
target on the literal degree-zero stalks. At these endpoints only arity
zero contributes to total degree zero, and there are no inputs in
degree -1. Closure is the actual normalized one-letter commutator.
We do not use ordinary module cohomology of qAc as the Yoneda target. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstTheta
open CategoryTheory
open DiagonalTower (Chain)
open scoped TensorProduct
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N T U : Coh R}

abbrev Closed (M N : Coh R) := LinearMap.ker (outgoingZero k (M:=M) (N:=N))

/-- Closedness against the actual reduced-letter coface forces the
underlying k-linear map to be R-linear, without a choice of lift. -/
def read (a : Closed k M N) : M.M →ₗ[R] N.M where
  toFun x := a.val x
  map_add' x y := a.val.map_add x y
  map_smul' r x := by
    have hc : face k (M:=M) (N:=N) a.val = 0 := LinearMap.mem_ker.mp a.property
    have hh : face k (M:=M) (N:=N) a.val
        (letter k r ⊗ₜ[k] (show stage k M 0 from x)) = 0 :=
      LinearMap.congr_fun hc _
    rw [face_pure k (M:=M) (N:=N) a.val r x] at hh
    exact sub_eq_zero.mp hh

/-- The representative assigned by the actual arity-zero restriction
of (7.2), retaining its verified one-letter closedness proof. -/
def thetaLinear (f : M.M →ₗ[R] N.M) : Closed k M N :=
  actualCycleZero k f

theorem thetaLinear_val (f : M.M →ₗ[R] N.M) :
    (thetaLinear k f).val = atZero k (M:=M) (N:=N) f := rfl

theorem read_thetaLinear (f : M.M →ₗ[R] N.M) : read k (thetaLinear k f) = f := by
  exact LinearMap.ext fun _ => rfl

theorem thetaLinear_read (a : Closed k M N) : thetaLinear k (read k a) = a := by
  apply Subtype.ext
  exact LinearMap.ext fun _ => rfl

/-- All closed rows, not only chosen representatives, are identified
with the literal source module morphisms. -/
def thetaHomEquiv (M N : Coh R) : (M.M →ₗ[R] N.M) ≃ Closed k M N where
  toFun := thetaLinear k
  invFun := read k
  left_inv := read_thetaLinear k
  right_inv := thetaLinear_read k

def identity (M : Coh R) : Closed k M M := thetaLinear k LinearMap.id

def composition (a : Closed k M N) (b : Closed k N T) : Closed k M T :=
  thetaLinear k ((read k b).comp (read k a))

/-- Composition really is ordinary zero-arity composition in (7.1);
the recovered R-linearity is used only to show the result is closed. -/
theorem composition_val (a : Closed k M N) (b : Closed k N T) :
    (composition k a b).val = b.val.comp a.val := by
  exact LinearMap.ext fun _ => rfl

theorem identity_val (M : Coh R) : (identity k M).val = LinearMap.id := atZero_id k

/-- Objects retain the same finite coherent module at degree zero. -/
structure Stalk (k R : Type u) [CommRing R] where
  underlying : Coh R

instance : Category.{u} (Stalk k R) where
  Hom A B := Closed k A.underlying B.underlying
  id A := identity k A.underlying
  comp a b := composition k a b
  id_comp a := by
    apply Subtype.ext
    exact LinearMap.ext fun _ => rfl
  comp_id a := by
    apply Subtype.ext
    exact LinearMap.ext fun _ => rfl
  assoc a b c := by
    apply Subtype.ext
    exact LinearMap.ext fun _ => rfl

def object (M : Coh R) : Stalk k R := ⟨M⟩

/-- This is the actual first Yoneda arrow on the given chain map. -/
def thetaChain (f : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    object k M ⟶ object k N :=
  thetaLinear k (f.app 0)

theorem thetaChain_val (f : Chain (StalkComplex.single M) (StalkComplex.single N)) :
    (thetaChain k f).val = StalkComplex.thetaZero k f := rfl

theorem thetaChain_id (M : Coh R) :
    thetaChain k (M:=M) (N:=M) (Chain.id (StalkComplex.single M)) =
      𝟙 (object k M) := rfl

theorem thetaChain_comp (f : Chain (StalkComplex.single M) (StalkComplex.single N))
    (g : Chain (StalkComplex.single N) (StalkComplex.single T)) :
    thetaChain k (Chain.comp g f) = thetaChain k f ≫ thetaChain k g := by
  apply Subtype.ext
  exact LinearMap.ext fun _ => rfl

#print axioms read
#print axioms thetaHomEquiv
#print axioms composition_val
#print axioms thetaChain_val
#print axioms thetaChain_comp
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FirstTheta
end
