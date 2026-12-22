import HigherReconstruction.PeifferBarPath
import HigherReconstruction.PeifferBarEdges

/-! # From abstract odd coordinates to the actual kernel, over the given H⁰ label -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]


open HHPrimitive PeifferLinear PeifferBridge TwoTerm HHBarMap.DGSide
namespace Labelled
variable {A B M N C D : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [Nontrivial A] [Nontrivial B]
  [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [CommRing C] [CommRing D] [Module C M] [Module D N]
  [SMulCommClass C k M] [SMulCommClass D k N]
  {a : FixedPhi.Actions k C A M} {b : FixedPhi.Actions k D B N}
  {Λ Γ U V : Type u} [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
  [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
  {X : Extension k A Λ U} {Y : Extension k B Γ V}
  {s : X.Choice} {r : Y.Choice}
  (p : Coefficients X s a) (q : Coefficients Y r b) (φ : A ≃ₐ[k] B)

abbrev model := source (chart k A M) a (minimal p s)
abbrev unital := isMinimal (chart k A M) a (minimal p s)
abbrev toDG := comparison (chart k A M) (Kernel.original X) p s
theorem lift_qi : Function.Bijective (Unary.onH ((model p).d₁_unary (Kernel.qModel X)
    (toDG p).amap)) := comparison_quasi (chart k A M) (Kernel.original X) p s

theorem representative (m : M) :
    unwrap X (COS.unaryLift (COS.taylor (Kernel.algebra X) (toDG p)) (unital p) (-2)
      (Fixed.oddTop (chart k A M) m)).val = (0,ι p m) := by
  rw [COS.lift_eq,Layer.lift_apply]
  change (Kernel.original X).ev (unary
    (comparison (chart k A M) (Kernel.original X) p s).f ((chart k A M).ev.symm (0,m))) = _
  rw [comparison_unary,LinearEquiv.apply_symm_apply]
  change (s.σ 0,ι p m) = _
  rw [map_zero]

theorem in_class (m : M) :
    Fixed.oddClass (Kernel.algebra X) (toDG p) m = Edges.kernelClass X (p.e.symm m) := by
  apply congrArg (At.boundaries (Kernel.algebra X).weight (Kernel.algebra X).dQ ((-2:ℤ)+1)).mkQ
  apply Subtype.ext
  apply (unwrap X).injective
  exact (representative p m).trans (Edges.representative_val X (p.e.symm m)).symm

def Both (ψ : LinearMap.ker X.bd → LinearMap.ker Y.bd) : Prop :=
  ∃ z : COS.Zigzag (COS.side (Kernel.algebra X)) (COS.side (Kernel.algebra Y)),
    (∀ h, COS.project (Kernel.algebra Y) (z.equiv 0 h) = φ (COS.project (Kernel.algebra X) h)) ∧
    ∀ m, Edges.kernelClass Y (ψ m) = z.equiv ((-2:ℤ)+1) (Edges.kernelClass X m)

theorem from_path (z : COS.Zigzag (COS.side (Kernel.algebra X)) (COS.side (Kernel.algebra Y)))
    (over : ∀ h, COS.project (Kernel.algebra Y) (z.equiv 0 h) =
      φ (COS.project (Kernel.algebra X) h)) :
    ∃ f : FixedPhi.FirstIso (minimal p s) (minimal q r), f.h0 = φ ∧
      ∀ m, Edges.kernelClass Y (q.e.symm (f.unary.e (p.e m))) =
        z.equiv ((-2:ℤ)+1) (Edges.kernelClass X m) := by
  obtain ⟨f,h,g⟩ := Fixed.along (toDG p) (toDG q) (lift_qi p) (lift_qi q) z over
  refine ⟨f,h,?_⟩
  intro m
  simpa only [in_class,LinearEquiv.symm_apply_apply] using g (p.e m)

theorem both_iff (cos : COS.HasEnvelope (model p) (unital p))
    (ψ : LinearMap.ker X.bd → LinearMap.ker Y.bd) :
    Both φ ψ ↔ ∃ f : FixedPhi.FirstIso (minimal p s) (minimal q r),
      f.h0 = φ ∧ ∀ m, q.e.symm (f.unary.e (p.e m)) = ψ m := by
  constructor
  · rintro ⟨z,h,l⟩
    obtain ⟨f,hf,g⟩ := from_path p q φ z h
    exact ⟨f,hf,fun m => (Edges.kernel_bij Y).1 ((g m).trans (l m).symm)⟩
  · rintro ⟨f,rfl,g⟩
    obtain ⟨Z,l⟩ := Fixed.realize_first (D₁:=Kernel.algebra X) (D₂:=Kernel.algebra Y)
      (toDG p) (toDG q) (lift_qi p) (lift_qi q) cos f
    refine ⟨Z.zigzag,Z.zigzag_commutes,?_⟩
    intro m
    simpa only [in_class,LinearEquiv.symm_apply_apply,g] using l (p.e m)

theorem cyclic_iff [Finite (MaximalSpectrum D)] (cos : COS.HasEnvelope (model p) (unital p))
    (h : FixedPhi.EndScalars b) (c : FixedPhi.Change a b φ)
    (u : X.Choice) (v : Y.Choice) :
    COS.Over φ (Kernel.algebra X) (Kernel.algebra Y) ↔
      c.transportEquiv '' FixedPhi.cyclic C (a.kappa (p.cycle u)) =
        FixedPhi.cyclic D (b.kappa (q.cycle v)) := by
  rw [same_cyclic p s u,same_cyclic q r v]
  exact Fixed.cyclic_iff (toDG p) (toDG q) (lift_qi p) (lift_qi q) cos h c

#print axioms from_path
#print axioms both_iff
#print axioms cyclic_iff
end Labelled
end HigherReconstruction.PeifferBar

