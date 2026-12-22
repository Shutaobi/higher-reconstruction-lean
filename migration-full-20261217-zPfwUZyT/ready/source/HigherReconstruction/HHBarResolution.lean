import HigherReconstruction.HHBarArity
import HigherReconstruction.HHBarEvaluation
import HigherReconstruction.HHBarDescent

/-!
# §4 (4.2): the only external bar-resolution interface

The cohomology argument p here selects the slice (p,p+1,p+2), so the Ext
degree is p+1. The external result applies to *evaluated*, normalized
two-ended bar cochains over Q only. Both the evaluation isomorphism and
its commutation with the actual Taylor pullback are proved on the literal
quotient of cycles by boundaries. No identification of HH(E,-) with Ext
is an input.
-/

namespace HigherReconstruction.HHBarMap

open HigherReconstruction.BarTriangular HigherReconstruction.HHArityCone
  HigherReconstruction.Spine.Coefficients
open scoped TensorProduct

variable {k A B R S T : Type*} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]

theorem componentwise_bijective {X Y : HHArityCone.System} (F : X.Hom Y)
    (bij : ∀ p, Function.Bijective (F.app p)) (p : ℤ) :
    Function.Bijective (F.onH p) := by
  constructor
  · apply (F.injective_iff p).mpr
    intro x _ w hw
    obtain ⟨v,rfl⟩ := (bij p).surjective w
    exact ⟨v,(bij (p+1)).injective (by rw [F.comm,hw])⟩
  · apply (F.surjective_iff p).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := (bij (p+1)).surjective y
    exact ⟨x,0,(bij ((p+1)+1)).injective (by rw [F.comm,hy,map_zero]),
      by rw [map_zero,zero_add]⟩

variable (U : RightAct k R S) (W : RightAct k R T) (M : Model k A R)

noncomputable def evaluatedSystem : HHArityCone.System where
  V p := ↥(barCochains k S T M.g M.u p)
  d p := (barD U W M p).toAddMonoidHom
  sq p x := barD_sq U W M p x

noncomputable def evalChain : (bar M (homActions U W)).Hom (evaluatedSystem U W M) where
  app p := (evalIso (k:=k) (S:=S) (T:=T) M.g M.u p).toLinearMap.toAddMonoidHom
  comm p x := by
    change evalIso M.g M.u (p+1) (d M (homActions U W) p x) =
      barD U W M p (evalIso M.g M.u p x)
    exact (eval_d U W M p x).symm

noncomputable def evalH (p : ℤ) :
    (bar M (homActions U W)).H p ≃+ (evaluatedSystem U W M).H p :=
  AddEquiv.ofBijective ((evalChain U W M).onH p)
    (componentwise_bijective (evalChain U W M) (fun q =>
      (evalIso (k:=k) (S:=S) (T:=T) M.g M.u q).bijective) p)

variable {M} {N : Model k B R} (t : Transition M N)

noncomputable def evaluatedPull : (evaluatedSystem U W N).Hom (evaluatedSystem U W M) where
  app p := (barPull M (N:=N) (S:=S) (T:=T) t.grade t.strict p).toAddMonoidHom
  comm p ψ := (barPull_chain U W M N t.grade t.strict t.id0 t.amap p ψ).symm

theorem evalChain_natural (p : ℤ) (φ : (bar N (homActions U W)).V p) :
    (evaluatedPull U W t).app p ((evalChain U W N).app p φ) =
      (evalChain U W M).app p ((t.pullback (homActions U W)).app p φ) := by
  change barPull M (N:=N) t.grade t.strict p (evalIso N.g N.u p φ) =
    evalIso M.g M.u p (pull t.grade t.strict p φ)
  simp [barPull]

theorem evalH_natural (p : ℤ) (x : (bar N (homActions U W)).H p) :
    (evaluatedPull U W t).onH p (evalH U W N p x) =
      evalH U W M p ((t.pullback (homActions U W)).onH p x) := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    change (evaluatedPull U W t).onH p ((evalChain U W N).onH p (z : (bar N (homActions U W)).H p)) =
      (evalChain U W M).onH p ((t.pullback (homActions U W)).onH p (z : (bar N (homActions U W)).H p))
    rw [System.Hom.onH_mk,System.Hom.onH_mk,System.Hom.onH_mk,System.Hom.onH_mk]
    exact congrArg (fun a : ((evaluatedSystem U W M).d (p+1)).ker =>
      (a : (evaluatedSystem U W M).H p)) (Subtype.ext (evalChain_natural U W t (p+1) z.val))

/-- The caller supplies only the conventional normalized bar-resolution
theorem over Q. This is precisely the Q-side input to the arity proof. -/
noncomputable def barExt (p : ℤ) {Ext : Type*}
    (resolution : (evaluatedSystem U W N).H p ≃ Ext) :
    (bar N (homActions U W)).H p ≃ Ext :=
  (evalH U W N p).toEquiv.trans resolution

end HigherReconstruction.HHBarMap

#print axioms HigherReconstruction.HHBarMap.evalH
#print axioms HigherReconstruction.HHBarMap.evalH_natural
#print axioms HigherReconstruction.HHBarMap.barExt

