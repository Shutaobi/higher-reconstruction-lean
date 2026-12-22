import HigherReconstruction.OddRoofDRMixed

/-! Signed permutation action on the genuine tensor of a graded direct
sum, specialized to the exact normalized target. No coalgebra claim. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetAction

open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym
open scoped TensorProduct DirectSum

set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 60000

variable {k : Type} [Field k] {m : ℕ}
variable (G : ℤ → Type) [∀ d, AddCommGroup (G d)] [∀ d, Module k (G d)]

abbrev Graded := ⨁ d : ℤ, G d
abbrev Tensor (m : ℕ) := ⨂[k] (_ : Fin m), Graded G

def letter (p : ℤ) : G p →ₗ[k] Graded G := DirectSum.lof k ℤ G p

def pure (d : Fin m → ℤ) (x : ∀ i, G (d i)) : Tensor (k:=k) G m :=
  PiTensorProduct.tprod k (fun i => letter (k:=k) G (d i) (x i))

def homogeneous (π : Equiv.Perm (Fin m)) (d : Fin m → ℤ) :
    (⨂[k] i, G (d i)) →ₗ[k] Tensor (k:=k) G m :=
  (Weight.χ k (inversions d π.symm) •
    (PiTensorProduct.map (fun i => letter (k:=k) G (d (π.symm i))))).comp
      (PiTensorProduct.reindex k (fun i => G (d i)) π).toLinearMap

theorem homogeneous_at (π : Equiv.Perm (Fin m)) (d : Fin m → ℤ)
    (x : ∀ i, G (d i)) :
    homogeneous (k:=k) G π d (PiTensorProduct.tprod k x) =
      Weight.χ k (inversions d π.symm) • pure (k:=k) G (d ∘ π.symm) (fun i => x (π.symm i)) := by
  let L := PiTensorProduct.map (fun i => letter (k:=k) G (d (π.symm i)))
  change Weight.χ k (inversions d π.symm) • L
    ((PiTensorProduct.reindex k (fun i => G (d i)) π).toLinearMap (PiTensorProduct.tprod k x)) = _
  have e : ((PiTensorProduct.reindex k (fun i => G (d i)) π).toLinearMap)
      (PiTensorProduct.tprod k x) = PiTensorProduct.tprod k (fun i => x (π.symm i)) :=
    PiTensorProduct.reindex_tprod π x
  exact (congrArg (fun v => Weight.χ k (inversions d π.symm) • L v) e).trans
    (congrArg (fun v : Tensor (k:=k) G m => Weight.χ k (inversions d π.symm) • v)
      (PiTensorProduct.map_tprod (fun i => letter (k:=k) G (d (π.symm i))) (fun i => x (π.symm i))))

def act (ρ : Equiv.Perm (Fin m)) : Tensor (k:=k) G m →ₗ[k] Tensor (k:=k) G m :=
  PiTensorProduct.lift (Mixed.glue (fun d =>
    (homogeneous (k:=k) G ρ.symm d).compMultilinearMap (PiTensorProduct.tprod k)))

theorem act_at (ρ : Equiv.Perm (Fin m)) (d : Fin m → ℤ) (x : ∀ i, G (d i)) :
    act (k:=k) G ρ (pure (k:=k) G d x) =
      Weight.χ k (inversions d ρ) • pure (k:=k) G (d ∘ ρ) (fun i => x (ρ i)) := by
  rw [act,pure,PiTensorProduct.lift.tprod]
  have h := Mixed.glue_at (k:=k) (B:=fun _ : Fin m => ℤ) (M:=fun _ d => G d)
    (Z:=Tensor (k:=k) G m)
    (fun d => (homogeneous (k:=k) G ρ.symm d).compMultilinearMap (PiTensorProduct.tprod k)) d x
  exact h.trans (by simpa only [Equiv.symm_symm] using homogeneous_at (k:=k) G ρ.symm d x)

theorem tensor_ext {Z : Type} [AddCommGroup Z] [Module k Z]
    {L M : Tensor (k:=k) G m →ₗ[k] Z}
    (h : ∀ (d : Fin m → ℤ) (x : ∀ i, G (d i)), L (pure (k:=k) G d x) = M (pure (k:=k) G d x)) : L=M := by
  apply PiTensorProduct.ext
  apply Mixed.glue_ext
  intro d x
  exact h d x

theorem act_one :
    act (k:=k) G (1 : Equiv.Perm (Fin m)) = LinearMap.id := by
  apply tensor_ext
  intro d x
  rw [act_at,inversions_id,show Weight.χ k 0 = 1 by simp [Weight.χ],one_smul,
    LinearMap.id_apply]
  rfl

theorem act_mul (ρ σ : Equiv.Perm (Fin m)) :
    act (k:=k) G (ρ*σ) = (act (k:=k) G σ).comp (act (k:=k) G ρ) := by
  apply tensor_ext
  intro d x
  rw [LinearMap.comp_apply,act_at,act_at,map_smul,act_at,smul_smul,sign_cocycle]
  rfl

def signed (m : ℕ) : RightAction k (Equiv.Perm (Fin m)) (Tensor (k:=k) G m) where
  act := act (k:=k) G
  one x := LinearMap.congr_fun (act_one (k:=k) G) x
  mul ρ σ x := LinearMap.congr_fun (act_mul (k:=k) G ρ σ) x

section Out
variable {I : Type} [Fintype I] [DecidableEq I] (P : Palette k I) (W : ℕ)

abbrev Degree (d : ℤ) := ↥(tail P .even (W:ℤ) 1 (d+1))
abbrev OutTensor (m : ℕ) := Tensor (k:=k) (Degree P W) m

def outSigned (m : ℕ) : RightAction k (Equiv.Perm (Fin m))
    (⨂[k] (_ : Fin m), Out P W) :=
  signed (k:=k) (Degree P W) m

theorem out_at (ρ : Equiv.Perm (Fin m)) (d : Fin m → ℤ) (x : ∀ i, Degree P W (d i)) :
    (outSigned P W m).act ρ
      (PiTensorProduct.tprod k (fun i => DirectSum.lof k ℤ (Degree P W) (d i) (x i))) =
      Weight.χ k (inversions d ρ) •
        PiTensorProduct.tprod k
          (fun i => DirectSum.lof k ℤ (Degree P W) (d (ρ i)) (x (ρ i))) :=
  act_at (k:=k) (Degree P W) ρ d x
end Out

#print axioms homogeneous_at
#print axioms act_at
#print axioms tensor_ext
#print axioms act_one
#print axioms act_mul
#print axioms signed
#print axioms out_at

end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetAction
end
