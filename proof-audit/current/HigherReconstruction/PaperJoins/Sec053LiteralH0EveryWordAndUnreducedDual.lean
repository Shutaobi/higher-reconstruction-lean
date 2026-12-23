import HigherReconstruction.PaperJoins.Sec053ActualEveryFullDualHHClassRepresentative
import HigherReconstruction.PaperJoins.Sec051ActualStableMarkToLiteralH0CechAndDual

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open FiniteQuotient FiniteQuotient.Standard ResidueDual
open D5Contact.Formal.Geometry CechSupport CechSupport.Lift.OriginalReductionPC CentreAtMCM
attribute [local instance] cechKModule51

universe u
variable {k R S M N D E : Type u} [Field k]
    [CommRing R] [Algebra k R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] [Module k M] [IsScalarTower k R M]
    [CommRing S] [Algebra k S] [IsLocalRing S] [AddCommGroup N]
    [Module S N] [Module k N] [IsScalarTower k S N]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    [Ring E] [Algebra k E] [Algebra (O k) E] [IsScalarTower k (O k) E]
    [IsLocalRing (O k)]
    (F : Parameter k (Stable R M) D) (G : Parameter k (Stable S N) E)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) F)
    (r : Lift (AlgEquiv.refl : Stable S N ≃ₐ[k] Stable S N) G)

omit [IsLocalRing (O k)] in
private theorem literalH0Word53 {X Y A B : Type u} [Ring X] [Ring Y] [Ring A] [Ring B]
    [Algebra k X] [Algebra k Y] [Algebra k A] [Algebra k B]
    (a : X ≃ₐ[k] A) (b : Y ≃ₐ[k] B) (phi : A ≃ₐ[k] B) (w : List B) :
    (((w.map b.symm).map ((a.trans phi).trans b.symm).symm).map a) = w.map phi.symm := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.map_cons]
    rw [ih]
    exact congrArg (fun y => y :: w.map phi.symm)
      ((congrArg a (congrArg a.symm (congrArg phi.symm (b.apply_symm_apply x)))).trans
        (a.apply_symm_apply _))

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1600000 in
/-- Read the actual HH cochain transport at the ordinary quotient's own words
and unreduced Cech test vectors. The same prescribed phi appears in every slot,
and on coefficients the inverse localization is precomposed, including on []. -/
theorem originalLiteralH0PhiEveryWord53
    (phi : (C R M).A k ≃ₐ[k] (C S N).A k) :
    let aa := actual (T:=R) (M:=M) k
    let bb := actual (T:=S) (M:=N) k
    let theta := (aa.trans phi).trans bb.symm
    let a := originalStableToH0Cech51 (R:=R) (M:=M) k l.t
    let b := originalStableToH0Cech51 (R:=S) (M:=N) k r.t
    let e := originalUnreducedThetaLoc53 F G theta l r
    let q := (a.symm.trans e).trans b
    let jA := omegaOnUnreducedCech51 AlgEquiv.refl F l
    let jB := omegaOnUnreducedCech51 AlgEquiv.refl G r
    let dA := originalStableToH0Dual51 (R:=R) (M:=M) k l.t
    let dB := originalStableToH0Dual51 (R:=S) (M:=N) k r.t
    ∀ (f : List ((C R M).A k) → originalCechOmega51 k R ((C R M).A k) l.t)
      (w : List ((C S N).A k)) (y : Loc.H r.t ((C S N).A k)),
    dB (jB (FixedPhi.Ordinary.push (F.intrinsic G theta).change
      (fun xs => jA.symm (dA.symm (f (xs.map aa)))) (w.map bb.symm))) y =
      f (w.map phi.symm) (q.symm y) := by
  intro aa bb theta a b e q jA jB dA dB f w y
  let fS := fun xs : List (Stable R M) => dA.symm (f (xs.map aa))
  have hw := originalCechThetaOnEveryRawWord53 F G theta l r fS (w.map bb.symm)
  have h := congrArg (fun z : originalCechOmega51 k S (Stable S N) r.t => z (b.symm y)) hw
  calc
    _ = fS ((w.map bb.symm).map theta.symm) (e.symm (b.symm y)) := h
    _ = f (((w.map bb.symm).map theta.symm).map aa) (a (e.symm (b.symm y))) := rfl
    _ = _ := congrArg (fun v => f v (a (e.symm (b.symm y)))) (literalH0Word53 aa bb phi w)

#print axioms originalLiteralH0PhiEveryWord53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
