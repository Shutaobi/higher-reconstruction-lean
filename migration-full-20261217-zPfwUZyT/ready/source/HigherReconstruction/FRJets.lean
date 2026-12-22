import HigherReconstruction.FRScalar
import HigherReconstruction.FRPresent

/-!
# The ordinary and completed D₅ algebras have literally the same central jets
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u
variable {R : Type u} [CommRing R] {S : Type u} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}
  {B : Type u} [Ring B] [Algebra R B] {D : Diagram b B}



namespace Presented
variable (p : Presented D) (hb : ∀ i, b i ∈ I) (n : ℕ)

def fromSeries : A I b →ₐ[R] Mod (I^n) B :=
  realize (under D (reduce (I^n) B)) (full_under _ _ p.one) hb
    (fun _ hr => scalar_zero _ hr)

theorem fromSeries_e (i : V) :
    p.fromSeries hb n (vtx I b i) = reduce (I^n) B (D.E i) :=
  realize_vtx (under D (reduce (I^n) B)) (full_under _ _ p.one) hb
    (fun _ hr => scalar_zero _ hr) i

theorem fromSeries_a (a : Edge) :
    p.fromSeries hb n (arr I b a) = reduce (I^n) B (D.X a) :=
  realize_arr (under D (reduce (I^n) B)) (full_under _ _ p.one) hb
    (fun _ hr => scalar_zero _ hr) a

theorem from_to (x : B) :
    p.fromSeries hb n (p.toSeries I x) = reduce (I^n) B x := by
  suffices e : (p.fromSeries hb n).comp (p.toSeries I) = reduce (I^n) B from DFunLike.congr_fun e x
  apply p.ext
  · intro i;rw [AlgHom.comp_apply,p.toSeries_e,p.fromSeries_e]
  · intro a;rw [AlgHom.comp_apply,p.toSeries_a,p.fromSeries_a]

theorem to_from (x : A I b) :
    onMod (I^n) (p.toSeries I) (p.fromSeries hb n x) = reduce (I^n) _ x := by
  suffices e : (onMod (I^n) (p.toSeries I)).comp (p.fromSeries hb n) =
      reduce (I^n) (A I b) from DFunLike.congr_fun e x
  apply unique_quot (under (diagram I b) (reduce (I^n) (A I b))) _ _ _ _ _
    (halt_mod (diagram I b) hb n)
  · intro i;rw [AlgHom.comp_apply,p.fromSeries_e,onMod_reduce,p.toSeries_e]
  · intro a;rw [AlgHom.comp_apply,p.fromSeries_a,onMod_reduce,p.toSeries_a];rfl
  · exact fun _ => rfl

include hb

theorem reflects (x : B) :
    p.toSeries I x ∈ scalar (I^n) (A I b) ↔ x ∈ scalar (I^n) B := by
  refine ⟨fun h => ?_,preserve _ _⟩
  rw [←reduce_zero,←p.from_to hb]
  obtain ⟨r,hr⟩ := (show ∃ f : Mod (I^n) (A I b) →ₐ[R] Mod (I^n) B,
      ∀ y, f (reduce _ _ y) = p.fromSeries hb n y from by
    refine ⟨Ideal.Quotient.liftₐ _ (p.fromSeries hb n) ?_,fun _ => rfl⟩
    intro y hy
    rw [mem_scalar] at hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro a ha z _
      rw [map_smul,Algebra.smul_def,scalar_zero _ ha,zero_mul]
    · intro y z hy hz
      rw [map_add,hy,hz,zero_add])
  rw [←hr,(reduce_zero _).mpr h,map_zero]

theorem dense (y : A I b) : ∃ x, p.toSeries I x - y ∈ scalar (I^n) (A I b) := by
  obtain ⟨x,hx⟩ := reduce_onto (I^n) (p.fromSeries hb n y)
  refine ⟨x,(reduce_equal _ _ _).mp ?_⟩
  rw [←onMod_reduce,hx,p.to_from hb]

end Presented
#print axioms Presented.reflects
#print axioms Presented.dense
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

