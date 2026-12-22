import HigherReconstruction.DiagonalBRTVCWBoundedSingularHom
import HigherReconstruction.DiagonalBRTVCWBoundedSingularStalkReads
import HigherReconstruction.DiagonalBRTVSYStalkGenericLimit

/-! Comparison with the three genuine old stalk limits in the
degrees relevant to H⁰. Each is the induced map of precisely the
signed Ω-stage row readings, using the module direct-limit property. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStalkLimits
open StalkBounded (object)
open BoundedSingularStage (Carrier transitionLinear)
open BoundedSingularStalkReads (readMinus readZero readPlus readMinus_step readZero_step readPlus_step)
open BoundedSingularHom (Limit rise j)
open GenericDiagram (shiftMinus shiftZero shiftPlus)
open GenericLimit (MinusLimit ZeroLimit PlusLimit jMinus jZero jPlus)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (M N : Coh R)

theorem minus_natural (s t : ℕ) (h : s ≤ t) :
    (readMinus k M N t).comp (rise k (object M) (object N) (-1) s t h) =
      (GenericDiagram.rise k (shiftMinus k M N) s t h).comp (readMinus k M N s) :=
  GenericDiagram.natural_iterates k (fun n => transitionLinear k (A:=object M) (B:=object N) (-1) n)
    (shiftMinus k M N) (readMinus k M N) (readMinus_step k M N) s t h

theorem zero_natural (s t : ℕ) (h : s ≤ t) :
    (readZero k M N t).comp (rise k (object M) (object N) 0 s t h) =
      (GenericDiagram.rise k (shiftZero k M N) s t h).comp (readZero k M N s) :=
  GenericDiagram.natural_iterates k (fun n => transitionLinear k (A:=object M) (B:=object N) 0 n)
    (shiftZero k M N) (readZero k M N) (readZero_step k M N) s t h

theorem plus_natural (s t : ℕ) (h : s ≤ t) :
    (readPlus k M N t).comp (rise k (object M) (object N) 1 s t h) =
      (GenericDiagram.rise k (shiftPlus k M N) s t h).comp (readPlus k M N s) :=
  GenericDiagram.natural_iterates k (fun n => transitionLinear k (A:=object M) (B:=object N) 1 n)
    (shiftPlus k M N) (readPlus k M N) (readPlus_step k M N) s t h

def minus : Limit k (object M) (object N) (-1) →ₗ[k] MinusLimit k M N :=
  Module.DirectLimit.map (readMinus k M N) (minus_natural k M N)

def zero : Limit k (object M) (object N) 0 →ₗ[k] ZeroLimit k M N :=
  Module.DirectLimit.map (readZero k M N) (zero_natural k M N)

def plus : Limit k (object M) (object N) 1 →ₗ[k] PlusLimit k M N :=
  Module.DirectLimit.map (readPlus k M N) (plus_natural k M N)

theorem minus_j (t : ℕ) (x : Carrier k (object M) (object N) t (-1)) :
    minus k M N (j k (object M) (object N) (-1) t x) = jMinus k M N t (readMinus k M N t x) :=
  Module.DirectLimit.map_apply_of (readMinus k M N) (minus_natural k M N) x

theorem zero_j (t : ℕ) (x : Carrier k (object M) (object N) t 0) :
    zero k M N (j k (object M) (object N) 0 t x) = jZero k M N t (readZero k M N t x) :=
  Module.DirectLimit.map_apply_of (readZero k M N) (zero_natural k M N) x

theorem plus_j (t : ℕ) (x : Carrier k (object M) (object N) t 1) :
    plus k M N (j k (object M) (object N) 1 t x) = jPlus k M N t (readPlus k M N t x) :=
  Module.DirectLimit.map_apply_of (readPlus k M N) (plus_natural k M N) x

#print axioms minus_j
#print axioms zero_j
#print axioms plus_j
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStalkLimits
end
