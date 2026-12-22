import HigherReconstruction.OddRoofDRLiteralTaylorLift

/-! Normalize the length-zero coefficient *inside* the two actual signed
fixed spaces. This accounts for the input factorial and the unique empty
cut, rather than introducing a unitality premise on the lift. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open DiscChart InvariantCut Grid.Sym
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 610000
set_option synthInstance.maxHeartbeats 130000

section
variable {k : Type} [Field k] (G : ℤ → Type)
  [∀ p, AddCommGroup (G p)] [∀ p, Module k (G p)]

def emptyWord : fixed (k:=k) G 0 := by
  refine ⟨TargetAction.pure (k:=k) G (fun _ : Fin 0 => 0) (fun _ => 0),?_⟩
  apply (Action.stable_iff (TargetAction.signed (k:=k) G 0) _).mpr
  intro σ
  change TargetAction.act G σ _ = _
  rw [show σ = 1 from Subsingleton.elim _ _,TargetAction.act_one,LinearMap.id_apply]

def emptyScalar : fixed (k:=k) G 0 →ₗ[k] k :=
  (PiTensorProduct.isEmptyEquiv (R:=k) (s:=fun _ : Fin 0 => TargetAction.Graded G) (Fin 0)).toLinearMap.comp (fixed (k:=k) G 0).subtype

theorem emptyScalar_word : emptyScalar (k:=k) G (emptyWord G) = 1 :=
  PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) (fun _ : Fin 0 => TargetAction.letter (k:=k) G 0 0)

theorem emptyScalar_injective : Function.Injective (emptyScalar (k:=k) G) :=
  (PiTensorProduct.isEmptyEquiv (R:=k) (s:=fun _ : Fin 0 => TargetAction.Graded G) (Fin 0)).injective.comp (fixed (k:=k) G 0).subtype_injective

theorem emptyScalar_reconstruct (x : fixed (k:=k) G 0) :
    emptyScalar G x • emptyWord G = x := by
  apply emptyScalar_injective G
  rw [map_smul,emptyScalar_word,smul_eq_mul,mul_one]
end

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W)
local notation "A" => Mixed.Grade k I W 1
local notation "D" => TargetAction.Degree P W

theorem Taylor_empty :
    TaylorCanonicalCut.F T 0 0 (emptyWord A) = emptyWord D := by
  apply Subtype.ext
  rw [TaylorCanonicalCut.F_read,SourceQuotient.invariant_factorial]
  change ((Nat.factorial 0:k)⁻¹) •
    Mixed.assemble T (fun _ : Fin 0 => 1) (fun _ => le_rfl) 0
     (Mixed.pureInput (fun _ => 1) (fun _ => 0) (repeated 0 (0:Weight.Pos k I W 1))) = _
  rw [Mixed.assemble_at,repeated_factorial]
  let u : Cut 0 0 := ⟨fun _ => 0,fun i => Fin.elim0 i,by simp⟩
  letI : Unique (Cut 0 0) := ⟨⟨u⟩,fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  rw [Fintype.sum_unique,show internal k (default : Cut 0 0) = 1 by simp [internal],one_smul,
    repeatedBlock,term_at]
  apply (PiTensorProduct.isEmptyEquiv (R:=k) (s:=fun _ : Fin 0 => TargetAction.Graded D) (Fin 0)).injective
  rw [PiTensorProduct.isEmptyEquiv_apply_tprod]
  exact (emptyScalar_word (k:=k) D).symm

theorem Taylor_scalar (x : sourceFamily k I W 0) :
    emptyScalar D (TaylorCanonicalCut.F T 0 0 x) = emptyScalar A x := by
  calc
    _ = emptyScalar D (TaylorCanonicalCut.F T 0 0 (emptyScalar A x • emptyWord A)) := by
      rw [emptyScalar_reconstruct]
    _ = _ := by rw [map_smul,Taylor_empty,map_smul,emptyScalar_word,smul_eq_mul,mul_one]

#print axioms emptyScalar_reconstruct
#print axioms Taylor_empty
#print axioms Taylor_scalar
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
