import HigherReconstruction.DiagonalBRTVDrinfeldWordJetComplex31

/-! The actual jet differential is square zero and obeys the original dg
Leibniz sign convention. Product is the lower-triangular jet product. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordJet31
open ExactDrinfeldFreeModel31 (LiteralWordLinear31)
open DiagonalWeights (twist)
open DiagonalTower (Cochain Chain)
universe u w
variable {k : Type u} [Field k]

variable {U V W Z : ℤ → LiteralWordLinear31 k}

theorem jetHomTwistZero31 {M : Type*} [AddCommGroup M] (p : ℤ) :
    twist p (0 : M) = 0 := by
  unfold twist
  split <;> simp

theorem jetHomComp_idLeft31 {p : ℤ} (f : JetHom31 U V p) :
    jetHomComp31 (zero_add p) (jetHomId31 V) f = f := by
  apply Prod.ext
  · exact jetGradComp_idLeft31 f.1
  · change jetGradComp31 (show 0+1+p=p+1 by omega) (0 : JetGraded31 V V 1) f.1 +
      twist 0 (jetGradComp31 (zero_add (p+1)) (jetGradId31 V) f.2) = f.2
    rw [jetGradComp_zeroLeft31,zero_add]
    change jetGradComp31 (zero_add (p+1)) (jetGradId31 V) f.2 = f.2
    exact jetGradComp_idLeft31 f.2

theorem jetHomComp_idRight31 {p : ℤ} (f : JetHom31 U V p) :
    jetHomComp31 (add_zero p) f (jetHomId31 U) = f := by
  apply Prod.ext
  · exact jetGradComp_idRight31 f.1
  · change jetGradComp31 (add_zero (p+1)) f.2 (jetGradId31 U) +
      twist p (jetGradComp31 (show p+(0+1)=p+1 by omega) f.1 (0 : JetGraded31 U U 1)) = f.2
    rw [jetGradComp_zeroRight31,jetHomTwistZero31,add_zero]
    exact jetGradComp_idRight31 f.2

theorem jetHomComp_assoc31 {p q r n t : ℤ} (e : p+q=n) (h : n+r=t)
    (f : JetHom31 W Z p) (g : JetHom31 V W q) (z : JetHom31 U V r) :
    jetHomComp31 h (jetHomComp31 e f g) z =
      jetHomComp31 (show p+(q+r)=t by omega) f (jetHomComp31 rfl g z) := by
  apply Prod.ext
  · exact jetGradComp_assoc31 e h rfl (show p+(q+r)=t by omega) f.1 g.1 z.1
  · change
      jetGradComp31 (show n+1+r=t+1 by omega)
        (jetGradComp31 (show p+1+q=n+1 by omega) f.2 g.1 +
          twist p (jetGradComp31 (show p+(q+1)=n+1 by omega) f.1 g.2)) z.1 +
        twist n (jetGradComp31 (show n+(r+1)=t+1 by omega) (jetGradComp31 e f.1 g.1) z.2) =
      jetGradComp31 (show p+1+(q+r)=t+1 by omega) f.2 (jetGradComp31 rfl g.1 z.1) +
        twist p (jetGradComp31 (show p+(q+r+1)=t+1 by omega) f.1
          (jetGradComp31 (show q+1+r=q+r+1 by omega) g.2 z.1 +
            twist q (jetGradComp31 (show q+(r+1)=q+r+1 by omega) g.1 z.2)))
    rw [jetGradComp_addLeft31,jetGradComp_twistLeft31,jetGradComp_addRight31,
      jetGradComp_twistRight31,DiagonalWeights.twist_sum,
      jetGradComp_assoc31 (show p+1+q=n+1 by omega) (show n+1+r=t+1 by omega)
        rfl (show p+1+(q+r)=t+1 by omega),
      jetGradComp_assoc31 (show p+(q+1)=n+1 by omega) (show n+1+r=t+1 by omega)
        (show q+1+r=q+r+1 by omega) (show p+(q+r+1)=t+1 by omega),
      jetGradComp_assoc31 e (show n+(r+1)=t+1 by omega)
        (show q+(r+1)=q+r+1 by omega) (show p+(q+r+1)=t+1 by omega)]
    rw [← jetTwistAdd31,e,add_assoc]

theorem jetHomComp_leibniz31 {p q n : ℤ} (e : p+q=n)
    (f : JetHom31 V W p) (g : JetHom31 U V q) :
    (jetHomComplex31 U W).d n (jetHomComp31 e f g) =
      jetHomComp31 (show p+1+q=n+1 by omega) ((jetHomComplex31 V W).d p f) g +
        twist p (jetHomComp31 (show p+(q+1)=n+1 by omega) f ((jetHomComplex31 U V).d q g)) := by
  apply Prod.ext
  · have htw := DiagonalWeights.twist_map (LinearMap.fst k (JetGraded31 U W (n+1))
      (JetGraded31 U W (n+1+1))) p
      (jetHomComp31 (show p+(q+1)=n+1 by omega) f ((jetHomComplex31 U V).d q g))
    exact (congrArg (fun x => jetGradComp31 (show p+1+q=n+1 by omega) f.2 g.1 + x) htw).symm
  · have htw := DiagonalWeights.twist_map (LinearMap.snd k (JetGraded31 U W (n+1))
      (JetGraded31 U W (n+1+1))) p
      (jetHomComp31 (show p+(q+1)=n+1 by omega) f ((jetHomComplex31 U V).d q g))
    change (0 : JetGraded31 U W (n+1+1)) =
      (jetGradComp31 (show p+1+1+q=n+1+1 by omega) (0 : JetGraded31 V W (p+1+1)) g.1 +
        twist (p+1) (jetGradComp31 (show p+1+(q+1)=n+1+1 by omega) f.2 g.2)) +
      (LinearMap.snd k (JetGraded31 U W (n+1)) (JetGraded31 U W (n+1+1)))
        (twist p (jetHomComp31 (show p+(q+1)=n+1 by omega) f ((jetHomComplex31 U V).d q g)))
    rw [htw]
    change (0 : JetGraded31 U W (n+1+1)) =
      (jetGradComp31 (show p+1+1+q=n+1+1 by omega) (0 : JetGraded31 V W (p+1+1)) g.1 +
        twist (p+1) (jetGradComp31 (show p+1+(q+1)=n+1+1 by omega) f.2 g.2)) +
      twist p (jetGradComp31 (show p+1+(q+1)=n+1+1 by omega) f.2 g.2 +
        twist p (jetGradComp31 (show p+(q+1+1)=n+1+1 by omega) f.1
          (0 : JetGraded31 U V (q+1+1))))
    rw [jetGradComp_zeroLeft31,jetGradComp_zeroRight31,jetHomTwistZero31,zero_add,add_zero,
      DiagonalWeights.twist_succ,neg_add_cancel]

#print axioms jetHomComp_idLeft31
#print axioms jetHomComp_idRight31
#print axioms jetHomComp_assoc31
#print axioms jetHomComp_leibniz31
end HigherReconstruction.PointRecovery.Morita.Table.DrinfeldWordJet31
end
