import D5ActualOrdinaryPolynomialToNativeRelativeLine
import Mathlib.Algebra.Polynomial.Laurent

/-! Čech on the SAME genuine native marked P¹: the free rank-one
modules on its positive and reciprocal affine charts, glued with
transition x⁻¹ (the tautological O(-1), in the first chart's
trivialization). The exact native overlap is the localization at
lineX, not a formal Laurent series. The split against integer
exponents shows H⁰=H¹=0 without a graph-fit or a sheaf hypothesis. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open LaurentPolynomial
universe u
variable (K : Type u) [Field K]
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 1800000

/-- The two actual affine charts are K[X]; we keep their existing identities. -/
private def p1AffineInv81 : LineAffineRing K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

private def p1AffineEquiv81 : Polynomial K ≃+* LineAffineRing K := by
  refine RingEquiv.ofRingHom (nativeOrdinaryLinePolynomialRead K) (p1AffineInv81 K) ?_ ?_
  · apply MvPolynomial.ringHom_ext
    · intro a
      change nativeOrdinaryLinePolynomialRead K (p1AffineInv81 K (MvPolynomial.C a))=MvPolynomial.C a
      rw [p1AffineInv81,MvPolynomial.eval₂Hom_C,nativeOrdinaryLinePolynomialRead_C]
    · rintro ⟨⟩
      change nativeOrdinaryLinePolynomialRead K (p1AffineInv81 K (lineX K))=lineX K
      rw [show p1AffineInv81 K (lineX K)=Polynomial.X from MvPolynomial.eval₂Hom_X' _ _ _,
        nativeOrdinaryLinePolynomialRead_X]
  · apply Polynomial.ringHom_ext
    · intro a
      change p1AffineInv81 K (nativeOrdinaryLinePolynomialRead K (Polynomial.C a))=Polynomial.C a
      rw [nativeOrdinaryLinePolynomialRead_C]
      exact MvPolynomial.eval₂Hom_C _ _ _
    · change p1AffineInv81 K (nativeOrdinaryLinePolynomialRead K Polynomial.X)=Polynomial.X
      rw [nativeOrdinaryLinePolynomialRead_X]
      exact MvPolynomial.eval₂Hom_X' _ _ _

private theorem actualLinePowers81 :
    (Submonoid.powers (Polynomial.X : Polynomial K)).map (p1AffineEquiv81 K).toMonoidHom =
      Submonoid.powers (lineX K) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (nativeOrdinaryLinePolynomialRead_X K)

private def p1LaurentEquiv81 : LaurentPolynomial K ≃+* LineCommonRing K :=
  IsLocalization.ringEquivOfRingEquiv (LaurentPolynomial K) (LineCommonRing K)
    (p1AffineEquiv81 K) (actualLinePowers81 K)

private theorem p1LaurentPos81 (p : Polynomial K) :
    p1LaurentEquiv81 K p.toLaurent = lineCommonRead K (p1AffineEquiv81 K p) := by
  rw [←LaurentPolynomial.algebraMap_eq_toLaurent]
  exact IsLocalization.ringEquivOfRingEquiv_eq (actualLinePowers81 K) p

private theorem p1LaurentInv81 :
    p1LaurentEquiv81 K (LaurentPolynomial.T (-1))=lineCommonInv K := by
  let E := p1LaurentEquiv81 K
  have hx : E (LaurentPolynomial.T 1)=lineCommonRead K (lineX K) := by
    rw [←Polynomial.toLaurent_X]
    exact (p1LaurentPos81 K Polynomial.X).trans
      (congrArg (lineCommonRead K) (nativeOrdinaryLinePolynomialRead_X K))
  have ht : (LaurentPolynomial.T 1 : LaurentPolynomial K)*LaurentPolynomial.T (-1)=1 := by
    rw [←LaurentPolynomial.T_add]
    norm_num
  have hp := congrArg E ht
  rw [map_mul,map_one,hx] at hp
  exact (IsLocalization.Away.algebraMap_isUnit (S:=LineCommonRing K) (lineX K)).mul_left_cancel
    (hp.trans (lineCommon_mul_inv K).symm)

private def negLaurent81 : Polynomial K→+*LaurentPolynomial K :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

private theorem actualLineNegativeChart81 (p : Polynomial K) :
    p1LaurentEquiv81 K (negLaurent81 K p) = lineOtherRead K (p1AffineEquiv81 K p) := by
  have h : (p1LaurentEquiv81 K).toRingHom.comp (negLaurent81 K) =
      (lineOtherRead K).comp (p1AffineEquiv81 K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change p1LaurentEquiv81 K (negLaurent81 K (Polynomial.C a)) =
        lineOtherRead K (p1AffineEquiv81 K (Polynomial.C a))
      have ha : negLaurent81 K (Polynomial.C a)=LaurentPolynomial.C a := by
        simp [negLaurent81]
      rw [ha,←Polynomial.toLaurent_C,p1LaurentPos81]
      change lineCommonRead K (nativeOrdinaryLinePolynomialRead K (Polynomial.C a)) =
        lineOtherRead K (nativeOrdinaryLinePolynomialRead K (Polynomial.C a))
      rw [nativeOrdinaryLinePolynomialRead_C]
      exact (lineOtherRead_scalar K a).symm
    · change p1LaurentEquiv81 K (negLaurent81 K Polynomial.X) =
        lineOtherRead K (p1AffineEquiv81 K Polynomial.X)
      have hx : negLaurent81 K Polynomial.X=LaurentPolynomial.T (-1) := by
        simp [negLaurent81]
      rw [hx,p1LaurentInv81]
      change lineCommonInv K=lineOtherRead K (nativeOrdinaryLinePolynomialRead K Polynomial.X)
      rw [nativeOrdinaryLinePolynomialRead_X,lineOtherRead_x]
  exact DFunLike.congr_fun h p

private def negativeTwisted81 (p : Polynomial K) : LaurentPolynomial K :=
  LaurentPolynomial.T (-1) * negLaurent81 K p

private theorem negativeTwistedMon81 (n : ℕ) (a : K) :
    negativeTwisted81 K (Polynomial.monomial n a) =
      Finsupp.single (-(n:ℤ)-1) a := by
  rw [negativeTwisted81,negLaurent81,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,
    LaurentPolynomial.T_pow,←mul_assoc,mul_comm (LaurentPolynomial.T (-1)) (LaurentPolynomial.C a),
    mul_assoc,←LaurentPolynomial.T_add,LaurentPolynomial.single_eq_C_mul_T]
  congr 2
  ring

private theorem p1PositiveCoeff81 (p : Polynomial K) (n : ℤ) :
    p.toLaurent n = if 0≤n then p.coeff n.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,Finsupp.add_apply,hp,hq,Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial j a =>
    rw [Polynomial.toLaurent_C_mul_T,←LaurentPolynomial.single_eq_C_mul_T,Finsupp.single_apply,
      Polynomial.coeff_monomial]
    by_cases h : 0≤n
    · rw [if_pos h]
      by_cases e : j=n.toNat
      · have he : (j:ℤ)=n := by omega
        rw [if_pos he,if_pos e]
      · have he : (j:ℤ)≠n := by omega
        rw [if_neg he,if_neg e]
    · rw [if_neg h,if_neg (show (j:ℤ)≠n by omega)]

private theorem p1TwistedCoeff81 (p : Polynomial K) (n : ℤ) :
    negativeTwisted81 K p n = if n<0 then p.coeff (-n-1).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : negativeTwisted81 K (p+q)=negativeTwisted81 K p+negativeTwisted81 K q := by
      simp only [negativeTwisted81,map_add,mul_add]
    rw [hadd,Finsupp.add_apply,hp,hq,Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial j a =>
    rw [negativeTwistedMon81,Finsupp.single_apply,Polynomial.coeff_monomial]
    by_cases h : n<0
    · rw [if_pos h]
      by_cases e : j=(-n-1).toNat
      · have he : -(j:ℤ)-1=n := by omega
        rw [if_pos he,if_pos e]
      · have he : -(j:ℤ)-1≠n := by omega
        rw [if_neg he,if_neg e]
    · rw [if_neg h,if_neg (show -(j:ℤ)-1≠n by omega)]

private def p1LaurentCech81 (p : Polynomial K × Polynomial K) : LaurentPolynomial K :=
  p.1.toLaurent-negativeTwisted81 K p.2

private theorem p1LaurentCechBijective81 : Function.Bijective (p1LaurentCech81 K) := by
  constructor
  · intro p q h
    apply Prod.ext
    · apply Polynomial.ext
      intro n
      have x := congrArg (fun a : LaurentPolynomial K => a (n:ℤ)) h
      change (p.1.toLaurent-negativeTwisted81 K p.2) (n:ℤ) =
        (q.1.toLaurent-negativeTwisted81 K q.2) (n:ℤ) at x
      have read : p.1.toLaurent (n:ℤ)-negativeTwisted81 K p.2 (n:ℤ) =
          q.1.toLaurent (n:ℤ)-negativeTwisted81 K q.2 (n:ℤ) := x
      simpa only [p1PositiveCoeff81,p1TwistedCoeff81,if_pos (Int.natCast_nonneg n),
        if_neg (not_lt_of_ge (Int.natCast_nonneg n)),Int.toNat_natCast,sub_zero] using read
    · apply Polynomial.ext
      intro n
      have x := congrArg (fun a : LaurentPolynomial K => a (-(n:ℤ)-1)) h
      change (p.1.toLaurent-negativeTwisted81 K p.2) (-(n:ℤ)-1) =
        (q.1.toLaurent-negativeTwisted81 K q.2) (-(n:ℤ)-1) at x
      have hneg : -(n:ℤ)-1<0 := by omega
      have hnat : (-(-(n:ℤ)-1)-1).toNat=n := by omega
      have read : p.1.toLaurent (-(n:ℤ)-1)-negativeTwisted81 K p.2 (-(n:ℤ)-1) =
          q.1.toLaurent (-(n:ℤ)-1)-negativeTwisted81 K q.2 (-(n:ℤ)-1) := x
      simpa only [p1PositiveCoeff81,p1TwistedCoeff81,if_neg (not_le_of_gt hneg),
        if_pos hneg,hnat,zero_sub,neg_inj] using read
  · intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a,rfl⟩ := hp
      obtain ⟨b,rfl⟩ := hq
      refine ⟨(a.1+b.1,a.2+b.2),?_⟩
      simp only [p1LaurentCech81,negativeTwisted81,map_add,mul_add]
      abel
    | C_mul_T j a =>
      by_cases h : 0≤j
      · have eq : (j.toNat:ℤ)=j := Int.toNat_of_nonneg h
        refine ⟨(Polynomial.monomial j.toNat a,0),?_⟩
        simp only [p1LaurentCech81,Polynomial.toLaurent_C_mul_T,negativeTwisted81,map_zero,mul_zero,sub_zero,eq]
      · have hneg : j<0 := lt_of_not_ge h
        let n : ℕ := (-j-1).toNat
        have eq : -(n:ℤ)-1=j := by dsimp [n]; omega
        refine ⟨(0,Polynomial.monomial n (-a)),?_⟩
        rw [p1LaurentCech81,map_zero,negativeTwistedMon81,eq,zero_sub,←Finsupp.single_neg,LaurentPolynomial.single_eq_C_mul_T,neg_neg]

/-- This is literally the section difference on the named chart pair:
on overlaps the coefficient in the reciprocal frame is multiplied
by x⁻¹. Using x or no factor instead would not have the same kernel. -/
def actualMarkedP1OminusOneCech81 (p : LineAffineRing K × LineAffineRing K) : LineCommonRing K :=
  lineCommonRead K p.1 - lineCommonInv K * lineOtherRead K p.2

theorem actualMarkedP1OminusOneCechBijective81 :
    Function.Bijective (actualMarkedP1OminusOneCech81 K) := by
  let e := p1AffineEquiv81 K
  let E := p1LaurentEquiv81 K
  have compare (p : Polynomial K × Polynomial K) :
      actualMarkedP1OminusOneCech81 K (e p.1,e p.2)=E (p1LaurentCech81 K p) := by
    rw [actualMarkedP1OminusOneCech81,p1LaurentCech81,map_sub,negativeTwisted81,map_mul,
      p1LaurentPos81,p1LaurentInv81,actualLineNegativeChart81]
  constructor
  · intro x y h
    let p : Polynomial K × Polynomial K := (e.symm x.1,e.symm x.2)
    let q : Polynomial K × Polynomial K := (e.symm y.1,e.symm y.2)
    have ep : (e p.1,e p.2)=x := by simp [p]
    have eq : (e q.1,e q.2)=y := by simp [q]
    have z := (p1LaurentCechBijective81 K).injective (E.injective
      ((compare p).symm.trans (by rw [ep, h, ←eq,compare])))
    exact ep.symm.trans ((congrArg (fun z : Polynomial K × Polynomial K => (e z.1,e z.2)) z).trans eq)
  · intro x
    obtain ⟨p,hp⟩ := (p1LaurentCechBijective81 K).surjective (E.symm x)
    exact ⟨(e p.1,e p.2),(compare p).trans ((congrArg E hp).trans (E.apply_symm_apply x))⟩

theorem actualMarkedP1OminusOneLocalFrameNonzero81 :
    (1 : LineAffineRing K)≠0 ∧ (1 : LineCommonRing K)≠0 := by
  let e := p1AffineEquiv81 K
  let E := p1LaurentEquiv81 K
  exact ⟨fun h => one_ne_zero (e.injective (e.map_one.trans (h.trans e.map_zero.symm))),
    fun h => one_ne_zero (E.injective (E.map_one.trans (h.trans E.map_zero.symm)))⟩

#print axioms actualMarkedP1OminusOneCechBijective81
#print axioms actualMarkedP1OminusOneLocalFrameNonzero81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
