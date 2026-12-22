import HigherReconstruction.HHBarCharUpperProbe

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

namespace Characteristic.Upper

/-! Actual dg algebra maps over A, then restriction to any k → A.
All arrows preserve 1 and multiplication on the nose. -/
open DiagonalDGA DiagonalTensor
namespace StrictMaps
variable {B C D : DiagonalDGA.Algebra.{u,u} A}

structure Strict (B C : DiagonalDGA.Algebra.{u,u} A) where
  f : Chain B.c C.c
  one : f.app 0 B.u = C.u
  mul : ∀ {i j n : ℤ} (e : i+j=n) (x : B.c.X i) (y : B.c.X j),
    f.app n (B.m e x y) = C.m e (f.app i x) (f.app j y)

def Strict.comp (g : Strict C D) (f : Strict B C) : Strict B D where
  f := g.f.comp f.f
  one := by simp only [Chain.comp,LinearMap.comp_apply,f.one,g.one]
  mul e x y := by simp only [Chain.comp,LinearMap.comp_apply,f.mul,g.mul]

theorem Strict.comp_cover {g : Strict C D} {f : Strict B C}
    (hg : Cover g.f) (hf : Cover f.f) (hinj : ∀ n, Function.Injective (g.f.app n)) :
    Cover (g.comp f).f where
  onto n := (hg.onto n).comp (hf.onto n)
  acyclic n x hx h := by
    obtain ⟨w,hw,ew⟩ := hf.acyclic n x hx (hinj _ (h.trans (map_zero _).symm))
    exact ⟨w,hw,by change g.f.app n (f.f.app n w) = 0;rw [ew,map_zero]⟩

variable {k : Type v} [Field k] (φ : k →+* A)
def overMul (B : DiagonalDGA.Algebra.{u,u} A) (e : i+j=n) :
    (forget φ B.c).X i →ₗ[k] (forget φ B.c).X j →ₗ[k] (forget φ B.c).X n where
  toFun x := {
    toFun := B.m e x
    map_add' := (B.m e x).map_add
    map_smul' a y := (B.m e x).map_smul (φ a) y }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change B.m e (x+y) z = B.m e x z + B.m e y z
    rw [map_add,LinearMap.add_apply]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    exact DFunLike.congr_fun ((B.m e).map_smul (φ a) x) z

def over (B : DiagonalDGA.Algebra.{u,u} A) : DiagonalDGA.Algebra.{v,u} k where
  c := forget φ B.c
  u := B.u
  m := overMul φ B
  du := B.du
  unit := B.unit
  assoc := B.assoc
  leibniz := B.leibniz

def ground (f : Strict B C) : Morphism (RingHom.id k) (over φ B) (over φ C) where
  f := {
    app n := {
      toFun := f.f.app n
      map_add' := (f.f.app n).map_add
      map_smul' a x := (f.f.app n).map_smul (φ a) x }
    comm := f.f.comm }
  one := f.one
  mul := f.mul

theorem ground_cover {f : Strict B C} (h : Cover f.f) : Cover (ground φ f).f :=
  ⟨h.onto,h.acyclic⟩

theorem ground_quasi {f : Strict B C} (h : Quasi f.f) : Quasi (ground φ f).f :=
  ⟨h.lift,h.detect⟩

#print axioms ground
#print axioms ground_quasi
end StrictMaps


end Characteristic.Upper
end HigherReconstruction
