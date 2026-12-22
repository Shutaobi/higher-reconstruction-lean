import HigherReconstruction.HRMarkedGraphSeamPrism
import HigherReconstruction.DiagonalSignedExpand
import HigherReconstruction.DiagonalJointPack
import HigherReconstruction.HHBarConvolution

/-!
# Actual prism values on the native original tensor words

Decode each original basis word through the actual reduced frame,
insert the original marked seam at every literal cut, then encode
the output through the actual ordinary frame. This produces a
graded linear map between the native word spaces. It is not yet an
identification of their differentials, nor a cohomology claim.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered Table.Walk Table.Graph PointRecovery.Morita.Hoch
open Arity
universe u v
variable {k : Type u} {A B : Type v} [Field k]
  {g : A → ℤ} {h : B → ℤ} {D : RawDG k g} {E : RawDG k h}
  {U V : DiagonalDGA.Algebra.{u,max u v} k}
  (N : Frame D U) (P : Frame E V)
  (F : (Table.single U).Embedding (Table.single V)) {r : ℤ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600

def auditGraphPrismWordOut (f : TermsAt (glue F) r) (w : List A) : Words k B :=
  let u := glyphs N w
  let q := u.deg+(r-1)
  letter (P.encode q (auditSeamPrism F f u q))

def auditNativeGraphPrism (f : TermsAt (glue F) r) : Words k A →ₗ[k] Words k B :=
  Finsupp.linearCombination k (fun w : FreeMonoid A => auditGraphPrismWordOut N P F f (FreeMonoid.toList w))

theorem audit_native_graph_prism_word (f : TermsAt (glue F) r) (w : List A) :
    auditNativeGraphPrism N P F f (word w) = auditGraphPrismWordOut N P F f w := by
  let b : FreeMonoid A → Words k B := fun l => auditGraphPrismWordOut N P F f (FreeMonoid.toList l)
  change Finsupp.linearCombination k b (Finsupp.single (FreeMonoid.ofList w) 1) =
    b (FreeMonoid.ofList w)
  exact (Finsupp.linearCombination_single (v:=b) k 1 _).trans (one_smul _ _)

theorem audit_native_graph_prism_word_grade (f : TermsAt (glue F) r) (w : List A) :
    auditNativeGraphPrism N P F f (word w) ∈ Homogeneous k h (degree g w+(r-2)) := by
  rw [audit_native_graph_prism_word]
  have Z : (glyphs N w).deg+(r-1)-1=degree g w+(r-2) := by rw [glyphs_deg]; omega
  rw [← Z]
  exact letter_grade (P.grade (auditSeamPrism F f (glyphs N w) ((glyphs N w).deg+(r-1))))

theorem audit_native_graph_prism_shift (f : TermsAt (glue F) r) :
    Shift g h (r-2) (auditNativeGraphPrism N P F f) := by
  intro j x hx
  let S := Homogeneous k h (j+(r-2))
  let Q := S.mkQ.comp (auditNativeGraphPrism N P F f)
  change auditNativeGraphPrism N P F f x ∈ S
  rw [← Submodule.Quotient.mk_eq_zero]
  apply linear_kill Q (P:=fun w => degree g w=j) _ hx
  intro w hw
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  unfold S
  rw [← hw]
  exact audit_native_graph_prism_word_grade N P F f w

#print axioms audit_native_graph_prism_word
#print axioms audit_native_graph_prism_word_grade
#print axioms audit_native_graph_prism_shift
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
