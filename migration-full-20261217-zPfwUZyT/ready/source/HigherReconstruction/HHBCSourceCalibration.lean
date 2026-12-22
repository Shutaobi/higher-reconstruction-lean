import HigherReconstruction.HHBCSourceDescent
import HigherReconstruction.OddRoofDRSourceQuotient
import HigherReconstruction.OddRoofDRProjectedIdentity
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open DiscChart Grid.Sym SourceQuotient
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W n : ℕ}
  (T : Series P W) (o : Weight.Labels I)
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000

theorem invariant_sourceOrbit (m d : ℕ) (x : SourcePair.S k I W 1 m) :
    fromInvariant T 1 le_rfl d (SourcePair.sourceOrbit m x) =
      FixedRange.intoFixed T (fun _ : Fin m => 1) (fun _ => le_rfl) d x := by
  rw [invariant_factorial T 1 le_rfl d]
  let f := FixedRange.intoFixed T (fun _ : Fin m => 1) (fun _ => le_rfl) d
  let ρ := sourceAction k I W m 1
  change (m.factorial:k)⁻¹ • f (Action.orbit ρ x) = f x
  rw [Action.orbit_apply,map_sum]
  have eq (σ : Equiv.Perm (Fin m)) : f (ρ.act σ x) = f x :=
    fixed_unchanged T 1 le_rfl d σ x
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul (R:=k),inv_smul_smul₀]
  exact_mod_cast Nat.factorial_ne_zero m

theorem fixed_pre (hSwap : Swap T) (z : SourcePair.SourceFixed k I W (2+n)) :
    core (fromInvariant T 1 le_rfl 1 (SourcePair.Q₂fixed o n z)).val =
      (Nat.factorial (2+n):k)⁻¹ •
        Mixed.totalTaylor T (fun _ : Fin (1+n) => 1) (fun _ => le_rfl)
          (SourcePair.Q₂ o n z.val) := by
  have e : SourcePair.Q₂fixed o n z =
      (Nat.factorial (2+n):k)⁻¹ • SourcePair.sourceOrbit (1+n) (SourcePair.Q₂ o n z.val) := rfl
  rw [e,map_smul, invariant_sourceOrbit]
  change (core (P:=P) (W:=W)) ((Nat.factorial (2+n):k)⁻¹ •
    (FixedRange.intoFixed T (fun _ : Fin (1+n) => 1) (fun _ => le_rfl) 1
      (SourcePair.Q₂ o n z.val)).val) = _
  rw [map_smul,FixedRange.fixed_read]
  exact congrArg ((Nat.factorial (2+n):k)⁻¹ • ·)
    (LinearMap.congr_fun (Mixed.assemble_core T (fun _ : Fin (1+n) => 1)
      (fun _ => le_rfl) hSwap (by omega)) (SourcePair.Q₂ o n z.val))

theorem calibrated_core (hEq : T.Equation o) (hSwap : Swap T)
    (z : SourcePair.SourceFixed k I W (2+n)) :
    core (fromInvariant T 1 le_rfl 1 (SourcePair.Q₂fixed o n z)).val =
      (Nat.factorial (2+n):k)⁻¹ •
        (core ((TargetUnary.targetUnary P W 1)
          (Mixed.assemble T (fun _ : Fin (2+n) => 1) (fun _ => le_rfl) 1 z.val)) +
        (2:k)⁻¹ • core ((TargetPair.Q₂ P W 0)
          (Mixed.assemble T (fun _ : Fin (2+n) => 1) (fun _ => le_rfl) 2 z.val))) := by
  rw [fixed_pre T o hSwap]
  exact congrArg ((Nat.factorial (2+n):k)⁻¹ • ·)
    (LinearMap.congr_fun (literal_core_equation T o hEq hSwap n) z.val).symm

/-- Both target rows use the same input tensor and hence the same input
factorial; linearity distributes it over their sum, not over each argument
of the target bracket independently. -/
theorem fixed_core_equation (hEq : T.Equation o) (hSwap : Swap T)
    (z : SourcePair.SourceFixed k I W (2+n)) :
    core (fromInvariant T 1 le_rfl 1 (SourcePair.Q₂fixed o n z)).val =
      core ((TargetUnary.targetUnary P W 1) (fromInvariant T 1 le_rfl 1 z).val) +
        (2:k)⁻¹ • core ((TargetPair.Q₂ P W 0) (fromInvariant T 1 le_rfl 2 z).val) := by
  rw [calibrated_core T o hEq hSwap,
    invariant_factorial T 1 le_rfl 1 z,invariant_factorial T 1 le_rfl 2 z]
  change _ = core ((TargetUnary.targetUnary P W 1) (_ • _)) +
        (2:k)⁻¹ • core ((TargetPair.Q₂ P W 0) (_ • _))
  rw [map_smul,map_smul,map_smul,map_smul,FixedRange.fixed_read,FixedRange.fixed_read,
    smul_add,smul_comm (2:k)⁻¹]
 
#print axioms fixed_core_equation
#print axioms invariant_sourceOrbit
#print axioms fixed_pre
#print axioms calibrated_core
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector
end
