import HigherReconstruction.HHPeriodRecovery
import HigherReconstruction.HHPeriodTau

/-!
# §4.1–2: the actual dg period and the free perfect object

Free right modules are used: a homogeneous element gives left
multiplication, so composing x followed by y gives y*x. The free-object
comparison is the ordinary Yoneda description of its graded endomorphisms.
The period is represented concretely by two closed elements, whose
products differ from one by specified boundaries in degree zero.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.HHBarMap.DGSide

variable {k : Type u} [Field k] {A L : AlgebraDG k}

abbrev Cy (A : AlgebraDG k) (i : ℤ) := At.cycles A.W A.d i

def cls (A : AlgebraDG k) (i : ℤ) : Cy A i →ₗ[k] H A i :=
  (At.boundaries A.W A.d i).mkQ

def unitCy (A : AlgebraDG k) : Cy A 0 := ⟨1,A.valid.unit,A.d_one⟩

def product {i j l : ℤ} (x : Cy A i) (y : Cy A j) (e : i+j=l) : Cy A l := by
  refine ⟨x.val*y.val,e ▸ A.valid.product x.property.1 y.property.1,?_⟩
  change A.d (x.val*y.val) = 0
  have dx : A.d x.val = 0 := x.property.2
  have dy : A.d y.val = 0 := y.property.2
  rw [A.valid.leibniz x.property.1,dx,dy,mul_zero,zero_mul,smul_zero,add_zero]

structure PeriodUnit (L : AlgebraDG k) (s : ℤ) where
  x : Cy L s
  y : Cy L (-s)
  xy : ∃ z ∈ L.W (-1), L.d z = x.val*y.val - 1
  yx : ∃ z ∈ L.W (-1), L.d z = y.val*x.val - 1

theorem product_one {i j : ℤ} (x : Cy L i) (y : Cy L j) (e : i+j=0)
    (h : ∃ z ∈ L.W (-1), L.d z = x.val*y.val - 1) :
    cls L 0 (product x y e) = cls L 0 (unitCy L) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (At.zero_iff _).mpr h

variable {O : Type v} {C : Cat.{u} O} {Q : O}

structure Free (A : AlgebraDG k) (C : Cat.{u} O) (Q : O) where
  gen : C.Generator Q
  cohom (i : ℤ) : H A i ≃+ C.W Q Q i
  one : (cohom 0 (cls A 0 (unitCy A))).val = C.one Q
  mul {i j l : ℤ} (x : Cy A i) (y : Cy A j) (e : j+i=l) :
    C.mul (cohom i (cls A i x)).val (cohom j (cls A j y)).val =
      (cohom l (cls A l (product y x e))).val

def Free.period (p : Free L C Q) {s : ℤ} (u : PeriodUnit L s) : C.Iso Q Q s where
  hom := (p.cohom s (cls L s u.x)).val
  inv := (p.cohom (-s) (cls L (-s) u.y)).val
  grade := (p.cohom s (cls L s u.x)).property
  cog := (p.cohom (-s) (cls L (-s) u.y)).property
  left := by
    rw [p.mul u.x u.y (show -s+s=0 by omega),product_one _ _ _ u.yx,p.one]
  right := by
    rw [p.mul u.y u.x (show s + -s=0 by omega),product_one _ _ _ u.xy,p.one]

theorem Free.vanish (p : Free L C Q) {s : ℤ} (hs : s < 0) (u : PeriodUnit L s)
    (X : O) : C.Bounded Q X ↔ C.IsZero X :=
  ⟨C.periodic_vanish p.gen hs (p.period u),
    fun h => ⟨0,fun _ _ x _ => C.to_zero h x⟩⟩


end HigherReconstruction.Periodic
