import HigherReconstruction.HJFinite
import HigherReconstruction.ICReduce
import HigherReconstruction.HEFree

/-!
# Adding the marked free summand preserves both the literal cut and the obstruction bounds
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 26000
variable {R S U V : Type u} [CommRing R] [CommRing S]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module S V]
    {t : R} {σ : R →+* S} {q : U →ₛₗ[σ] V}
open HigherReconstruction.D5Contact.Formal.Geometry
open Fibre.FibreLift Recognition.Periodic.Depth


def augmented (q : U →ₛₗ[σ] V) : (R × U) →ₛₗ[σ] (S × V) where
  toFun a := (σ a.1,q a.2)
  map_add' _ _ := Prod.ext (map_add σ _ _) (map_add q _ _)
  map_smul' _ _ := Prod.ext (map_mul σ _ _) (map_smulₛₗ q _ _)

theorem QuotMap.augment (p : QuotMap t q)
    (h : ∀ a, σ a = 0 ↔ ∃ b, t * b = a) : QuotMap t (augmented q) := by
  refine ⟨p.scalars,?_,?_⟩
  · intro x
    obtain ⟨a,ha⟩ := p.scalars x.1
    obtain ⟨b,hb⟩ := p.onto x.2
    exact ⟨(a,b),Prod.ext ha hb⟩
  · intro a
    constructor
    · intro e
      obtain ⟨r,hr⟩ := (h a.1).mp (congrArg Prod.fst e)
      obtain ⟨b,hb⟩ := (p.ker a.2).mp (congrArg Prod.snd e)
      exact ⟨(r,b),Prod.ext hr hb⟩
    · rintro ⟨b,rfl⟩
      exact Prod.ext ((h _).mpr ⟨b.1,rfl⟩) ((p.ker _).mpr ⟨b.2,rfl⟩)

theorem add_free {x : R} (e : NullPower U t x) : NullPower (R × U) t x := by
  obtain ⟨n,a,F,_,_,_,_,i,p,g⟩ := e
  refine ⟨n,(0 : Module.End R R).prodMap a,R × F,inferInstance,inferInstance,
    inferInstance,Fibre.McKay.finite_pair,(LinearMap.id (R:=R) (M:=R)).prodMap i,
    (x^n • (LinearMap.id (R:=R) (M:=R))).prodMap p,fun z => Prod.ext ?_ (g z.2)⟩
  change x^n • z.1 = x^n • z.1 - t • (0:R)
  rw [smul_zero,sub_zero]

#print axioms QuotMap.augment
#print axioms add_free

end HigherReconstruction.FiniteQuotient.Central

