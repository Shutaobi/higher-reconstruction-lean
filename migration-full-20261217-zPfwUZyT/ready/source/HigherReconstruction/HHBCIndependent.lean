import HigherReconstruction.HHBCHomotopy
import HigherReconstruction.HHBCRealization
/-!
## The quotient map does not depend on the comparison lift

For a closed degree p+1 cochain φ, the primitive for the difference of
two restrictions is (−1)^(p+1) φ ∘ H. Neither existence nor independence
of the restricted linear map requires the full-faithfulness hypothesis.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.BCL
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive
open scoped TensorProduct
universe u
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
variable {k Λ A Q R B I S T X Y Z : Type u} [Field k]
  [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
  [Ring Q] [Algebra k Q]
  {M : Model k B R} {N : Model k I A} {D : DGSide M Λ} {P : DGSide N Q}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup Z] [Module k Z] [AddCommGroup S] [Module k S]
  [AddCommGroup T] [Module k T]

variable {j : Arrow D P} {q : R →ₐ[k] A} {U : RightAct k A S}
  (h : j.Over q)
  (l m : Comparison j (normalResolution D (inflate q U)) (normalResolution P U))
  (W : RightAct k A T)

private theorem sign_square (i : ℤ) : koszulSign k i * koszulSign k i = 1 := by
  unfold koszulSign
  split <;> simp

theorem boundary_of_change (p : ℤ) (φ : normalCochains P W S (p+1))
    (closed : normalHomD P U W (p+1) φ = 0) :
    ∃ b, normalHomD D (inflate q U) (inflate q W) p b =
      pre l W h (p+1) φ - pre m W h (p+1) φ := by
  have c : ∀ y, φ.val (normalD P U y) = 0 := by
    intro y
    have d : (normalHomD P U W (p+1) φ).val y = 0 := by rw [closed]; rfl
    rw [normalHomD_formula,LinearMap.smul_apply,LinearMap.comp_apply] at d
    have e := congrArg (fun x : T => koszulSign k (p+1+1) • x) d
    simpa only [smul_smul,sign_square,one_smul,smul_zero] using e
  obtain ⟨H,hH,eH⟩ := l.homotopic m (Normal.nonpositive D S (by decide))
  have hb : φ.val.comp H ∈ normalCochains D (inflate q W) S p := by
    apply (pulled_hom (U:=U) h W p _).mp
    have e := (concentrated_hom P W _ _).mpr φ.property
    constructor
    · intro x a
      exact (congrArg φ.val (hH.1 x a)).trans (e.1 _ (j.alg a))
    · intro i z hz
      have a := e.2 (i+(-1)) _ (hH.2 i z hz)
      rw [show i+(-1)+(p+1)=i+p by omega] at a
      exact a
  let b : normalCochains D (inflate q W) S p := ⟨φ.val.comp H,hb⟩
  refine ⟨koszulSign k (p+1) • b,?_⟩
  rw [map_smul]
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  change koszulSign k (p+1) • (normalHomD D (inflate q U) (inflate q W) p b).val z =
    φ.val (l.map z) - φ.val (m.map z)
  rw [normalHomD_formula,LinearMap.smul_apply,LinearMap.comp_apply,smul_smul,
    sign_square,one_smul,← map_sub,← eH z,map_add]
  exact (zero_add _).symm.trans (congrArg (fun x : T => x + φ.val (H (normalD D (inflate q U) z)))
    (c (H z)).symm)

theorem independent (p : ℤ) : (complex l W h).onH p = (complex m W h).onH p := by
  apply LinearMap.ext
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ φ =>
    obtain ⟨b,hb⟩ := boundary_of_change h l m W p φ.val (LinearMap.mem_ker.mp φ.property)
    change (Submodule.Quotient.mk ((complex l W h).cycles p φ) :
        (linearNormal D (inflate q U) (inflate q W)).H p) =
      Submodule.Quotient.mk ((complex m W h).cycles p φ)
    exact (Submodule.Quotient.eq _).mpr ⟨b,Subtype.ext hb⟩

theorem ext_unique (ff : FullyFaithful j) (i : ℤ) :
    extAlong h l W ff i = extAlong h m W ff i := by
  apply LinearEquiv.ext
  intro x
  exact LinearMap.congr_fun (independent h l m W (i-1)) x

#print axioms boundary_of_change
#print axioms independent
#print axioms ext_unique
end HigherReconstruction.PeifferBar.NCCR.BCL
end
