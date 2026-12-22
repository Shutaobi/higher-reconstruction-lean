import HigherReconstruction.HR67OriginalIWCoverExtOneReducedProjection

/-! On the actual cover Ext¹(M, ΩM), the two ordinary compositions
induce opposite-side multiplication on the same reduced algebra.
Both formulas read the actual lift r of the same a, before applying
contravariant Ext² or local duality. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity ResidueDual
universe u

variable {K S R M : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
  (U : Frame F M) [Algebra K S] [Algebra K R] [Module K M]
  [IsScalarTower K R M] [IsScalarTower K S M] [IsScalarTower K S R]
  {B D : Type u} [Ring B] [Algebra K B] [Ring D] [Algebra K D] [Algebra (O K) D]
  [IsScalarTower K (O K) D] (φ : Stable R M ≃ₐ[K] B) (Q : Parameter K B D)

theorem nativeIWCoverExtOneReducedProjection_mul
    (a : Module.End R M) (g : Module.End R (Fin n → R)) (r x : Module.End R U.syz)
    (proj : U.cover.p.comp g = a.comp U.cover.p)
    (inc : g.comp U.cover.i = U.cover.i.comp r) :
    letI := reducedScalars φ Q
    let p : Module.End R U.syz →ₗ[R] Through.HomCoker U.syz U.cover.i :=
      (LinearMap.range (Through.restrict U.syz U.cover.i)).mkQ
    let P := nativeIWCoverExtOneReducedProjection U φ Q
    let b := Q.q (φ (Ideal.Quotient.mk (freeIdeal R M) a))
    (P.toFun (p (x.comp r)) = P.toFun (p x) * b) ∧
      (P.toFun (p (r.comp x)) = b * P.toFun (p x)) := by
  letI := reducedScalars φ Q
  let p : Module.End R U.syz →ₗ[R] Through.HomCoker U.syz U.cover.i :=
    (LinearMap.range (Through.restrict U.syz U.cover.i)).mkQ
  let P : Through.HomCoker U.syz U.cover.i →ₗ[R] D := nativeIWCoverExtOneReducedProjection U φ Q
  let b := Q.q (φ (Ideal.Quotient.mk (freeIdeal R M) a))
  let s : Module.End R U.syz →+* Stable R U.syz := Ideal.Quotient.mk (freeIdeal R U.syz)
  let v : Stable R U.syz →+* D := (U.dualQ φ Q).toRingHom
  have hx : P.toFun (p x) = v (s x) := nativeIWCoverExtOneReducedProjection_mk U φ Q x
  have hr : v (s r) = b := U.dualQ_lift φ Q a g r proj inc
  change (P.toFun (p (x.comp r)) = P.toFun (p x) * b) ∧
    (P.toFun (p (r.comp x)) = b * P.toFun (p x))
  constructor
  · calc
      P.toFun (p (x.comp r)) = (v.comp s) (x * r) :=
        nativeIWCoverExtOneReducedProjection_mk U φ Q (x.comp r)
      _ = v (s x) * v (s r) := (v.comp s).map_mul x r
      _ = P.toFun (p x) * b := congrArg₂ (· * ·) hx.symm hr
  · calc
      P.toFun (p (r.comp x)) = (v.comp s) (r * x) :=
        nativeIWCoverExtOneReducedProjection_mk U φ Q (r.comp x)
      _ = v (s r) * v (s x) := (v.comp s).map_mul r x
      _ = b * P.toFun (p x) := congrArg₂ (· * ·) hr hx.symm

#print axioms nativeIWCoverExtOneReducedProjection_mul
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame
