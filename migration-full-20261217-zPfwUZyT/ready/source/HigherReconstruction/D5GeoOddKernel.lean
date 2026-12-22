import HigherReconstruction.D5GeoOddMap

/-!
An explicit homotopy gives a finite free factorization, and conversely.
The vanishing on the opposite cokernel only gives the first matrix;
the other equation follows by cancellation over the ambient ring.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u

variable {K S R M N : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1100000

namespace Frame
variable (U : Frame F M) (V : Frame F.turn N) [Algebra K S]

theorem odd_boundary (z : F.ZU K) (a : MF.E S m n) (ha : F.e a = z.val) :
    Through.Via (U.oddAct V z) := by
  obtain ⟨g,hg⟩ := h.down (V.e.p.comp (-a.2))
  refine ⟨Fin m → R,inferInstance,inferInstance,inferInstance,inferInstance,U.dual.j,g,?_⟩
  intro v
  obtain ⟨w,rfl⟩ := U.e.onto v
  rw [U.dual.jp,hg,oddAct_on,←ha]
  change V.e.p (-(a.2 (F.d₀ w)))=V.e.p (F.d₀ (a.1 w)-a.2 (F.d₀ w))
  have e : F.d₀=V.e.i := V.first
  rw [map_neg,map_sub,e,V.e.zero,zero_sub]

theorem lift_odd_null (z : F.ZU K) (hz : Through.Via (U.oddAct V z)) :
    ∃ b : (Fin m → S) →ₗ[S] (Fin m → S),
      ∀ w, V.e.p (b (F.d₀ w))=V.e.p (z.val.1 w) := by
  obtain ⟨P,_,_,_,_,a,g,ag⟩ := hz
  obtain ⟨l,hl⟩ := U.dual.right.proj U.dual.dual_right a
  have hj (w : M) : l (U.dual.j w)=a w := hl w
  obtain ⟨b,hb⟩ := Module.projective_lifting_property V.e.p
    (((g.comp l).restrictScalars S).comp (h.reduced m)) V.e.onto
  have hb' (v) : V.e.p (b v)=g (l (h.reduced m v)) := LinearMap.congr_fun hb v
  refine ⟨b,fun w => ?_⟩
  have hu : U.dual.j (U.e.p w)=h.reduced m (F.d₀ w) := U.dual.jp w
  rw [hb',←hu,hj,ag,oddAct_on]

theorem odd_homotopy (z : F.ZU K) (hz : Through.Via (U.oddAct V z)) :
    ∃ a : MF.E S m n, F.e a = z.val := by
  obtain ⟨b,hb⟩ := U.lift_odd_null V z hz
  obtain ⟨a,ha⟩ := V.e.factor (z.val.1 - b.comp F.d₀) (fun w => by
    rw [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,hb,sub_self])
  have ha' (w) : F.d₀ (a w) = z.val.1 w - b (F.d₀ w) :=
    (LinearMap.congr_fun (show F.d₀ = V.e.i from V.first) (a w)).trans (ha w)
  have p (w) : F.d₀ (a w) - (-b) (F.d₀ w) = z.val.1 w := by
    rw [ha',LinearMap.neg_apply,sub_neg_eq_add,sub_add_cancel]
  have q (v) : F.d₁ ((-b) v)-a (F.d₁ v)=z.val.2 v := by
    apply F.d₀_inj h.reg
    rw [map_sub,F.d₀₁,ha',F.d₀₁,map_smul,LinearMap.neg_apply,smul_neg,
      eq_neg_of_add_eq_zero_left (anticommute z v)]
    abel
  exact ⟨(a,-b),Prod.ext (LinearMap.ext p) (LinearMap.ext q)⟩

theorem odd_exact (z : F.ZU K) :
    U.oddAct V z ∈ Through.nulls R M N ↔ ∃ a : MF.E S m n, F.e a=z.val := by
  rw [Through.nulls_iff U.dual.right U.dual.dual_right]
  exact ⟨U.odd_homotopy V z,fun ⟨a,ha⟩ => U.odd_boundary V z a ha⟩


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
