import HigherReconstruction.HHBCComplex
import HigherReconstruction.HHBCQuotient

/-! ## Realizing the named fully faithful restriction on normalized bar Ext

We use fullness to lift a cocycle modulo a genuine boundary, and
faithfulness to reflect such a boundary. Cohomology classes are
applied to the chain map given by precomposition on the nose. -/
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
  (l : Comparison j (normalResolution D (inflate q U)) (normalResolution P U))
  (W : RightAct k A T)

theorem normal_diff (P : DGSide N Q) (U : RightAct k A S)
    (p : ℤ) (f : normalCochains P W S p) :
    HomD (normalTarget P U) (concentrated P W) p f.val =
      (normalHomD P U W p f).val :=
  concentrated_differential P U W p f

theorem pulled_diff (D : DGSide M Λ) (j : Arrow D P)
    (q : R →ₐ[k] A) (U : RightAct k A S)
    (p : ℤ) (f : normalCochains D (inflate q W) S p) :
    HomD (normalTarget D (inflate q U)) (j.pull (concentrated P W)) p f.val =
      (normalHomD D (inflate q U) (inflate q W) p f).val :=
  normal_diff (inflate q W) D (inflate q U) p f

theorem iso_on_classes (ff : FullyFaithful j) (p : ℤ) :
    Function.Bijective ((complex l W h).onH p) := by
  obtain ⟨full,faithful⟩ := ff _ _ _ (normalTarget P U) (concentrated P W)
    (normalTarget D (inflate q U)) (Normal.internal P S) (concentrated_internal P W)
    (Normal.internal D S) (normal_projective P U) (normal_projective D (inflate q U))
    l.map l.quasi p
  apply bijective_onH
  · intro g hg
    have cg : Cycle (normalTarget D (inflate q U)) (j.pull (concentrated P W)) (p+1) g.val := by
      refine ⟨(pulled_hom (U:=U) h W _ _).mpr g.property,?_⟩
      rw [pulled_diff W D j q U (p+1) g]
      exact congrArg Subtype.val hg
    obtain ⟨f,⟨hf,cf⟩,b,hb,eb⟩ := full g.val cg
    let x : normalCochains P W S (p+1) := ⟨f,(concentrated_hom P W _ _).mp hf⟩
    let y : normalCochains D (inflate q W) S p := ⟨b,(pulled_hom (U:=U) h W _ _).mp hb⟩
    refine ⟨x,Subtype.ext ?_,y,Subtype.ext ?_⟩
    · exact (normal_diff W P U (p+1) x).symm.trans cf
    · exact (pulled_diff W D j q U p y).symm.trans eb
  · rintro f hf ⟨b,hb⟩
    have cf : Cycle (normalTarget P U) (concentrated P W) (p+1) f.val := by
      refine ⟨(concentrated_hom P W _ _).mpr f.property,?_⟩
      exact (normal_diff W P U (p+1) f).trans (congrArg Subtype.val hf)
    obtain ⟨c,hc,ec⟩ := faithful f.val cf ⟨b.val,(pulled_hom (U:=U) h W _ _).mpr b.property,
      (pulled_diff W D j q U p b).trans (congrArg Subtype.val hb)⟩
    let x : normalCochains P W S p := ⟨c,(concentrated_hom P W _ _).mp hc⟩
    exact ⟨x,Subtype.ext ((normal_diff W P U p x).symm.trans ec)⟩

def extAlong (ff : FullyFaithful j) (i : ℤ) :
    NormalH P U W i ≃ₗ[k] NormalH D (inflate q U) (inflate q W) i :=
  LinearEquiv.ofBijective ((complex l W h).onH (i-1)) (iso_on_classes h l W ff (i-1))

theorem extAlong_mk (ff : FullyFaithful j) (i : ℤ)
    (x : LinearMap.ker ((linearNormal P U W).d (i-1+1))) :
    extAlong h l W ff i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((complex l W h).cycles (i-1) x) := rfl

#print axioms normal_diff
#print axioms iso_on_classes
#print axioms extAlong
#print axioms extAlong_mk
end HigherReconstruction.PeifferBar.NCCR.BCL
end
