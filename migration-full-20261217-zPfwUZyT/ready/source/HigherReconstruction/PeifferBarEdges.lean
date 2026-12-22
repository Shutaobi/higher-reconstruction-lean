import HigherReconstruction.PeifferBarLayers
import HigherReconstruction.PeifferBarAdjoin

/-! # Cohomology coordinates on strict two-term dg maps -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]


open PeifferLinear PeifferBridge TwoTerm HHPrimitive HHBarMap.DGSide
namespace Edges
variable {A B Λ Γ U V : Type u} [Ring A] [Ring B] [Ring Λ] [Ring Γ]
  [AddCommGroup U] [AddCommGroup V] [Algebra k A] [Algebra k B] [Algebra k Λ]
  [Algebra k Γ] [Module k U] [Module k V]
  {X : Extension k A Λ U} {Y : Extension k B Γ V}
  {φ : A ≃ₐ[k] B} (f : StrictMap X Y)
variable (P : Chart k Λ U) (Q : Chart k Γ V)

theorem onTotal_weight {i : ℤ} {z : Total X} (h : z ∈ (side X P).weight i) :
    onTotal f z ∈ (side Y Q).weight i := by
  have inc : (side X P).weight i ≤
      ((side Y Q).weight i).comap (onTotal f).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have deg : InDegree (f.mapPair (P.elt j)) (P.g j) := by
      constructor
      · intro hn
        apply (P.elt_deg j).1
        intro e
        exact hn (by rw [f.pair_apply];simp [e])
      · intro hn
        apply (P.elt_deg j).2
        intro e
        exact hn (by rw [f.pair_apply];simp [e])
    have vec := (side Y Q).weight_vec (Q.ev.symm (f.mapPair (P.elt j))) i fun t ht =>
      (congrArg (· + 1) (Q.weight deg t ht)).trans hj
    change (unwrap Y).symm (Q.ev (Q.ev.symm (f.mapPair (P.elt j)))) ∈ _ at vec
    rw [LinearEquiv.apply_symm_apply] at vec
    exact vec
  exact inc h

def strict : StrictDG (side X P).weight (side X P).dQ (side Y Q).weight (side Y Q).dQ where
  alg := onTotal f
  grade h := onTotal_weight f P Q h
  chain := onTotal_d f P Q

theorem projected (over : f.Over φ) (h : COS.H (COS.side (side X P)) 0) :
    COS.project (side Y Q) ((strict f P Q).onH 0 h) = φ (COS.project (side X P) h) := by
  obtain ⟨x,rfl⟩ := (At.boundaries (side X P).weight (side X P).dQ 0).mkQ_surjective h
  rw [StrictDG.onH_mk,COS.project_mk,COS.project_mk]
  exact over (unwrap X x.val).1

variable [Nontrivial A] [Nontrivial B]

def kernelClass (X : Extension k A Λ U) : LinearMap.ker X.bd →ₗ[k]
    At.H (Kernel.algebra X).weight (Kernel.algebra X).dQ ((-2:ℤ)+1) :=
  Fixed.oddClass (Kernel.algebra X) (Kernel.strict X)

theorem kernel_bij (X : Extension k A Λ U) : Function.Bijective (kernelClass X) :=
  Fixed.odd_class_bij (Kernel.strict X) (Kernel.strict_quasi X) (Kernel.algebra X)

theorem projects_bij (X : Extension k A Λ U) : Function.Bijective (COS.project (Kernel.algebra X)) :=
  COS.project_bijective _ (HHSemi.presents_minimal _ (Kernel.strict X) (Kernel.minimal_unary X)
    (Kernel.strict_quasi X) (Fixed.coordinates _ _))

def representative (X : Extension k A Λ U) (m : LinearMap.ker X.bd) :
    At.cycles (Kernel.algebra X).weight (Kernel.algebra X).dQ ((-2:ℤ)+1) :=
  COS.unaryLift (COS.taylor (Kernel.algebra X) (Kernel.strict X))
    (isMinimal _ _ _) (-2) (Fixed.oddTop (Kernel.even X) m)

theorem representative_val (X : Extension k A Λ U) (m : LinearMap.ker X.bd) :
    unwrap X (representative X m).val = (0,m.val) := by
  rw [representative,COS.lift_eq,Layer.lift_apply]
  let T := Kernel.chosen X
  change (Kernel.original X).ev (unary
    (comparison (Kernel.even X) (Kernel.original X) (Kernel.coefficients T) T).f
    ((Kernel.even X).ev.symm (0,m))) = _
  rw [comparison_unary,LinearEquiv.apply_symm_apply]
  change (T.σ 0,m.val) = _
  rw [map_zero]

def strictKernel := strict f (Kernel.original X) (Kernel.original Y)

theorem mapped (m : LinearMap.ker X.bd) :
    (strictKernel f).onH ((-2:ℤ)+1) (kernelClass X m) = kernelClass Y (f.onKernel m) := by
  apply congrArg (At.boundaries (Kernel.algebra Y).weight (Kernel.algebra Y).dQ ((-2:ℤ)+1)).mkQ
  apply Subtype.ext
  apply (unwrap Y).injective
  change f.mapPair (unwrap X (representative X m).val) = unwrap Y (representative Y (f.onKernel m)).val
  rw [representative_val,representative_val,f.pair_apply]
  simp only [map_zero]
  rfl

theorem outside (X : Extension k A Λ U) (i : ℤ) (hi : i ≠ 0) (hi' : i ≠ -1)
    (h : COS.H (COS.side (Kernel.algebra X)) i) : h = 0 := by
  obtain ⟨q,rfl⟩ : ∃ q : ℤ, i = q + 1 := ⟨i-1,by omega⟩
  obtain ⟨x,rfl⟩ := (COS.classes_bijective (Kernel.algebra X) (Kernel.strict X)
    (isMinimal _ _ _) (Kernel.strict_quasi X) q).2 h
  have hz : x = 0 := by
    apply Subtype.ext
    apply Finsupp.ext
    intro a
    change x.val a = 0
    by_contra hn
    have eq : (Kernel.even X).g a = q := out_weight x (Finsupp.mem_support_iff.mpr hn)
    have lo := (Kernel.even X).two a
    omega
  rw [hz,map_zero]

set_option maxHeartbeats 700000 in
theorem quasi (over : f.Over φ) (h : Function.Bijective f.onKernel) :
    (strictKernel f).QuasiIso := by
  intro i
  by_cases h0 : i = 0
  · subst i
    apply (Function.Bijective.of_comp_iff' (projects_bij Y) _).mp
    have h' : ⇑(COS.project (Kernel.algebra Y)) ∘ ⇑((strictKernel f).onH 0) =
        ⇑φ ∘ ⇑(COS.project (Kernel.algebra X)) := funext (projected f _ _ over)
    rw [h']
    exact φ.bijective.comp (projects_bij X)
  by_cases h1 : i = -1
  · have h' : i = (-2:ℤ) + 1 := by omega
    rw [h']
    apply (Function.Bijective.of_comp_iff _ (kernel_bij X)).mp
    rw [show ⇑((strictKernel f).onH ((-2:ℤ)+1)) ∘ ⇑(kernelClass X) =
      ⇑(kernelClass Y) ∘ ⇑f.onKernel from funext (mapped f)]
    exact (kernel_bij Y).comp h
  constructor
  · intro z w _
    exact (outside X i h0 h1 z).trans (outside X i h0 h1 w).symm
  · intro z
    exact ⟨0,(map_zero _).trans (outside Y i h0 h1 z).symm⟩

def edge (over : f.Over φ) (h : Function.Bijective f.onKernel) :
    COS.Edge (COS.side (Kernel.algebra X)) (COS.side (Kernel.algebra Y)) :=
  ⟨strictKernel f,quasi f over h⟩

#print axioms strict
#print axioms representative_val
#print axioms mapped
#print axioms quasi
end Edges
end HigherReconstruction.PeifferBar

