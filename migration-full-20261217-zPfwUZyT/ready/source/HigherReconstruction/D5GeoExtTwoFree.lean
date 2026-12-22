import HigherReconstruction.D5GeoExtTwoPre

/-!
Two explicit canonical presentations (the usual free
module on the underlying set) and the next two differentials. These are
not intended for dimension estimates: no finiteness premise is needed.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
namespace ExtTwo
open FiniteQuotient.Recognition.Periodic
universe u
set_option maxHeartbeats 310000

namespace Free
variable (R X : Type u) [CommRing R] [AddCommGroup X] [Module R X]

abbrev P := X →₀ R

def aug : P R X →ₗ[R] X := Finsupp.linearCombination R id

theorem onto : Function.Surjective (aug R X) :=
  fun x => ⟨Finsupp.single x 1,by simp [aug]⟩

abbrev syz := LinearMap.ker (aug R X)

def step : Slice R (syz R X) (P R X) X := cover _ (onto R X)

abbrev s₂ := syz R (syz R X)
abbrev s₃ := syz R (s₂ R X)
abbrev p₁ := P R (syz R X)
abbrev p₂ := P R (s₂ R X)
abbrev p₃ := P R (s₃ R X)

def d : p₁ R X →ₗ[R] P R X := (step R X).i.comp (aug R (syz R X))

theorem d_exact (x : P R X) : aug R X x=0 ↔ ∃ y, d R X y=x := by
  constructor
  · intro hx
    obtain ⟨z,rfl⟩ := ((step R X).exactness x).mp hx
    obtain ⟨y,hy⟩ := onto R (syz R X) z
    exact ⟨y,congrArg (step R X).i hy⟩
  · rintro ⟨y,rfl⟩
    exact (step R X).zero _

theorem dd_exact (x : p₁ R X) : d R X x=0 ↔ ∃ y, d R (syz R X) y=x := by
  rw [←d_exact,d,LinearMap.comp_apply]
  exact map_eq_zero_iff (step R X).i (step R X).inj

theorem d_comp_d : (d R X).comp (d R (syz R X))=0 :=
  LinearMap.ext fun y => (dd_exact R X _).mpr ⟨y,rfl⟩

abbrev Ext := Cokernel (step R (syz R X))

def inducedBy (a : Module.End R X) : Module.End R (Ext R X) :=
  contra (step R X) (step R (syz R X)) a

theorem inducedBy_apply {a : Module.End R X} {z : Module.End R (s₂ R X)}
    (h : Twice (step R X) (step R (syz R X)) a z) (w : s₂ R X →ₗ[R] R) :
    inducedBy R X a (cl (step R (syz R X)) w)=cl (step R (syz R X)) (w.comp z) :=
  contra_apply _ _ h w


end Free

end ExtTwo
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
