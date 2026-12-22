import HigherReconstruction.HEHom
import HigherReconstruction.GMSummand

/-!
# A nonlifting example with t regular and every endomorphism scalar
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open FiniteQuotient FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open IsLocalRing
universe u
variable {R M N A B : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
set_option maxHeartbeats 1700000



namespace TestIdeal
open Cech.Time
variable {x y t : R}

/-- The ideal (t,x) as an R-module. -/
abbrev I (t x : R) := part [x,t] R

theorem factors (a : R) : a ∈ I t x ↔ ∃ b c, t * b + x * c = a := by
  rw [I,Depth.cons]
  constructor
  · rintro ⟨w,hw,c,rfl⟩
    obtain ⟨b,rfl⟩ := (one_part _).mp hw
    exact ⟨b,c,rfl⟩
  · rintro ⟨b,c,rfl⟩
    exact ⟨_,(one_part _).mpr ⟨b,rfl⟩,c,rfl⟩

def X (t x : R) : I t x := ⟨x,(factors _).mpr ⟨0,1,by simp⟩⟩
def T (t x : R) : I t x := ⟨t,(factors _).mpr ⟨1,0,by simp⟩⟩

theorem time (h : Weak R [y,x,t]) : Cech.Time.Regular t (I t x) :=
  fun _ _ e => Subtype.ext (regular_head h (congrArg Subtype.val e))

theorem scalar (h : Weak R [y,x,t]) (a : R) (e : x*a ∈ part [t] R) :
    ∃ b, t*b = a := (one_part _).mp (h.1.2 a e)

theorem multiples_of_X (h : Weak R [y,x,t]) (a : R) (b : R) (e : t*b=x*a) :
    reduce t (I t x) (a • X t x) = 0 := by
  obtain ⟨w,rfl⟩ := scalar h a ((one_part _).mpr ⟨b,e⟩)
  rw [mul_smul,kill]

theorem scalar_map (h : Weak R [y,x,t]) (f : Module.End R (I t x)) :
    ∃ a : R, ∀ z : I t x, a • z = f z := by
  have comm (z : I t x) : t * (f z).val = z.val * (f (T t x)).val := by
    have e : t • z = z.val • T t x := Subtype.ext (mul_comm t z.val)
    exact congrArg Subtype.val ((map_smul f t z).symm.trans
      ((congrArg f e).trans (map_smul f z.val _)))
  obtain ⟨a,ha⟩ := scalar h (f (T t x)).val
    ((one_part _).mpr ⟨(f (X t x)).val,comm (X t x)⟩)
  refine ⟨a,fun z => Subtype.ext (regular_head h ?_)⟩
  change t*(a*z.val) = t*(f z).val
  rw [comm,←ha,mul_comm z.val,mul_assoc]

theorem end_equiv (h : Weak R [y,x,t]) :
    Function.Bijective (LinearMap.lsmul R (I t x)) := by
  constructor
  · intro a b e
    have eq : a*t = b*t := congrArg Subtype.val (LinearMap.congr_fun e (T t x))
    exact regular_head h ((mul_comm t a).trans (eq.trans (mul_comm b t)))
  · intro f
    obtain ⟨a,ha⟩ := scalar_map h f
    exact ⟨a,LinearMap.ext ha⟩

#print axioms time
#print axioms scalar_map
#print axioms end_equiv
end TestIdeal

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

