import HigherReconstruction.D5GeoKoszulParameters

/-!
For E ↪ G → N exact at G, compare three lifts of px,qx,rx.
With δₚᵩ = qu - pv the Koszul identity is
rδₚᵩ = qδₚᵣ - pδᵩᵣ.
If r is regular modulo (p,q) on E, the two first lifts can
therefore be corrected to satisfy qu = pv exactly in G.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
namespace Koszul
open FiniteQuotient.Recognition.Periodic
open Depth
universe u
variable {R M P N : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]
    {p q r : R}
set_option maxHeartbeats 300000

variable (e : M →ₗ[R] P) (f : P →ₗ[R] N)
    (inj : Function.Injective e) (ker : ∀ y, f y=0 ↔ ∃ z, e z=y)
    {x : N} {u v w : P}

include ker in
theorem obstruction (hu : f u=p • x) (hv : f v=q • x) :
    ∃ a, e a=q • u-p • v := by
  apply (ker _).mp
  rw [map_sub,map_smul,map_smul,hu,hv,smul_comm q p,sub_self]

include inj in
theorem identity {a b c : M}
    (ha : e a=q • u-p • v) (hb : e b=r • u-p • w) (hc : e c=r • v-q • w) :
    r • a=q • b-p • c := by
  apply inj
  rw [map_smul,map_sub,map_smul,map_smul,ha,hb,hc,smul_sub,smul_sub,smul_sub,
    smul_comm q p w,sub_sub_sub_cancel_right,smul_comm r q u,smul_comm r p v]

include inj ker in
theorem correct (reg : Weak M [r,q,p])
    (hu : f u=p • x) (hv : f v=q • x) (hw : f w=r • x) :
    ∃ u' v', f u'=p • x ∧ f v'=q • x ∧ q • u'=p • v' := by
  obtain ⟨a,ha⟩ := obstruction e f ker hu hv
  obtain ⟨b,hb⟩ := obstruction e f ker hu hw
  obtain ⟨c,hc⟩ := obstruction e f ker hv hw
  obtain ⟨s,t,g⟩ := third reg a b c (identity e inj ha hb hc)
  have hz (y : M) : f (e y)=0 := (ker _).mpr ⟨y,rfl⟩
  have h := (congrArg e g).trans ha
  rw [map_add,map_smul,map_smul] at h
  refine ⟨u-e t,v+e s,by rw [map_sub,hz,hu,sub_zero],by rw [map_add,hz,hv,add_zero],?_⟩
  rw [smul_sub,smul_add,sub_eq_iff_eq_add,sub_eq_iff_eq_add.mp h.symm,
    add_comm (p • e s + q • e t),add_assoc]

end Koszul
end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
