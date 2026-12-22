import HigherReconstruction.DiagonalBRTVLiteralConeTestArrows31
 import HigherReconstruction.DiagonalBRTVLiteralClosedCokerMap31
 
 /-! The actual closed first arrow of the fixed literal block cone,
 read on the original odd-to-even cokernels before constructing the
 Coker of the whole cone. No choices of cone or Coker representatives. -/
 noncomputable section
 namespace HigherReconstruction.PointRecovery.Morita.Z2
 
 universe u v
 variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
 variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
     (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
 
 theorem literalConeInput_parityBlock_mulVec31 (i : ℤ) (x : Q.size.part A i) :
     (literalZeroBlock31 φ (literalConeInput31 φ Q T h hg).val i x).val =
       g.mulVec x.val :=
   rfl
 
 #print axioms literalConeInput_parityBlock_mulVec31
 end HigherReconstruction.PointRecovery.Morita.Z2
 
 namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
 open FormalDiagonalHessian PointRecovery.Morita Z2
 universe u
 variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
 variable (s : Fibre k R F) (Q T : Z2.Factor (P k I) F)
 variable {g : Matrix T.size.idx Q.size.idx (P k I)}
     (h : g ∈ Q.size.entries T.size (P k I) 0) (hg : T.D*g=g*Q.D)
 
 theorem literalConeInput_onCoker_matrixRep31 (x : Q.size.part (P k I) 0) :
     let z := Z2.literalConeInput31 (algebraMap k (P k I)) Q T h hg
     let y := Z2.literalZeroBlock31 (algebraMap k (P k I)) z.val 0 x
     onLiteralClosedCoker31 s z ((LinearMap.range Q.d₁).mkQ x) =
       (LinearMap.range T.d₁).mkQ y ∧ y.val = g.mulVec x.val := by
   exact ⟨onLiteralClosedCoker_mk31 s
       (Z2.literalConeInput31 (algebraMap k (P k I)) Q T h hg) x,
     Z2.literalConeInput_parityBlock_mulVec31 (algebraMap k (P k I)) Q T h hg 0 x⟩
 
 #print axioms literalConeInput_onCoker_matrixRep31
 end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
 end
 