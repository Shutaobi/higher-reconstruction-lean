import HigherReconstruction.HRFormsMixed
import HigherReconstruction.HRFormsTower

/-! Interlaced tensor rows of literal subspaces. This works for every
simplex and every exterior degree; it is not a check only on vertices
or pure time polynomials. -/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
variable {k : Type} [Field k] {r n : ℕ}
variable {V : Fin r → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {B : Type} [AddCommGroup B] [Module k B]
set_option maxHeartbeats 1000000

abbrev relativeTensorRange33 {U : Type} [AddCommGroup U] [Module k U]
    (S : Submodule k B) :=
  LinearMap.range (S.subtype.rTensor U)

theorem signed_relativeRange33 (p e : Fin r→ℤ) (F : MultilinearMap k V B)
    (S : ∀ i, Submodule k (V i)) (R : Submodule k B)
    (hF : ∀ x, (∀ i,x i∈S i) → F x∈R)
    (x : ∀ i, Mixed k V e n i)
    (hx : ∀ i,x i∈relativeTensorRange33 (U:=↥(piece k n (e i))) (S i)) :
    signed p e F n x∈relativeTensorRange33 (U:=Forms k n) R := by
  let G : MultilinearMap k (fun i=>↥(S i)) R :=
    (F.compLinearMap (fun i=>(S i).subtype)).codRestrict R
      (fun y=>hF (fun i=>(y i).val) (fun i=>(y i).property))
  choose y hy using hx
  refine ⟨signed p e G n y,?_⟩
  rw [signed_post p e G F (fun i=>(S i).subtype) R.subtype (fun _=>rfl)]
  congr 1
  exact funext hy

/-- Tensoring a subspace by a vector space is injective, over the same
ground field. We use the explicit linear retraction of the inclusion,
not a finite dimensionality assumption on the forms. -/
theorem relativeTensorSubtype_injective33 (S : Submodule k B)
    (U : Type) [AddCommGroup U] [Module k U] :
    Function.Injective (S.subtype.rTensor U) := by
  obtain ⟨s,hs⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have h : Function.LeftInverse (s.rTensor U) (S.subtype.rTensor U) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | tmul a b =>
      have e : s (S.subtype a)=a := DFunLike.congr_fun hs a
      rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,e]
  exact h.injective

/-- Removing the ambient inclusion of a prescribed form-degree summand
preserves the exact relative coefficient range. -/
theorem relativeTensorRange_of_formSubtype33 {U : Type} [AddCommGroup U] [Module k U]
    (R : Submodule k B) (L : Submodule k U)
    (x : B ⊗[k] L)
    (hx : L.subtype.lTensor B x∈relativeTensorRange33 (U:=U) R) :
    x∈relativeTensorRange33 (U:=↥L) R := by
  obtain ⟨s,hs⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  obtain ⟨y,hy⟩ := hx
  refine ⟨s.lTensor R y,?_⟩
  have hc (z : R ⊗[k] U) :
      R.subtype.rTensor L (s.lTensor R z) = s.lTensor B (R.subtype.rTensor U z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
    | tmul a b => rfl
  rw [hc,hy]
  clear hy y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul a b =>
    have e : s (L.subtype b)=b := DFunLike.congr_fun hs b
    rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,e]

#print axioms signed_relativeRange33
#print axioms relativeTensorSubtype_injective33
#print axioms relativeTensorRange_of_formSubtype33
end HigherReconstruction.HRForms
