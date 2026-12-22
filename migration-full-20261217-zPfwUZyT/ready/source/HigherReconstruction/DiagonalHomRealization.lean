import HigherReconstruction.DiagonalDualMaps
import HigherReconstruction.DiagonalTransportTower

/-!
# Actual Δᵣ = Δ ⊗ Tᵣ* and the column realization of Hom(Δᵣ,Δ)

Both Laurent parameters remain present. The degree-n maps are exactly
those all of whose columns have the required shifted degrees. The source
has the original curvature. The transition and augmentation are actual
precompositions, including the sign on every shifted dual column.
-/

namespace HigherReconstruction.DiagonalHom

noncomputable section
open DiagonalTower DiagonalWeights DiagonalDual DiagonalEnd
open FormalDiagonalHessian CompletedDiagonalFormal CompletedDiagonalOperators
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]

abbrev Base (k : Type u) (I : Type v) [Field k] := Ext (S k I) (V k I)
abbrev Approx (k : Type u) (I : Type v) [Field k] [Fintype I] :=
  Src (S k I) (Base k I) (axes I)
abbrev Maps (k : Type u) (I : Type v) [Field k] [Fintype I] :=
  Approx k I →ₗ[S k I] Base k I

abbrev up (k : Type u) (I : Type v) [Field k] [Fintype I] :=
  advance (Base k I) (variableIn (Periodic k) (S k I)) (axes I)

abbrev aug (k : Type u) (I : Type v) [Field k] [Fintype I] :=
  project (S k I) (Base k I) (axes I)

variable (F : MvPowerSeries I (Periodic k))

abbrev approxD (r : ℕ) : Module.End (S k I) (Approx k I) :=
  dualD (DDelta F) (powerIn (Periodic k) (S k I) r) (axes I)

theorem approx_curvature [CharZero k] (r : ℕ) (x : Approx k I) :
    approxD F r (approxD F r x) = (period * put (difference F)) • x := by
  apply dualD_square
  intro y
  rw [← Module.End.mul_apply, DDelta_square, scalar_apply]

theorem advance_chain (r : ℕ) (x : Approx k I) :
    approxD F (r+1) (up k I x) = up k I (approxD F r x) :=
  advance_D _ _ _ _ (fun i => power_step i r) _ _

theorem augment_chain (r : ℕ) (x : Approx k I) :
    aug k I (approxD F r x) = DDelta F (aug k I x) :=
  project_D _ _ _ _

theorem augment_transition (x : Approx k I) : aug k I (up k I x) = aug k I x :=
  project_advance _ _ _

def inc (n : ℤ) : (endComplex F).X n →ₗ[Coeff k I] Ops (S k I) (V k I) :=
  (slice k I n).subtype

theorem inc_inj (n : ℤ) : Function.Injective (inc F n) := Subtype.val_injective

theorem inc_range (n : ℤ) (t : Ops (S k I) (V k I)) : deg n t ↔ ∃ x, inc F n x = t := by
  constructor
  · intro h
    exact ⟨⟨t,h⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact x.property

theorem inc_d (n : ℤ) (x : (endComplex F).X n) (z : Base k I) :
    inc F (n+1) ((endComplex F).d n x) z =
    DDelta F (inc F n x z) - twist n (inc F n x (DDelta F z)) := by
  change delta (DDelta F) x.val z = DDelta F (x.val z) - twist n (x.val (DDelta F z))
  rw [delta_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    parity_twist n x.val x.property, twist_apply]

def columnsMap (r : ℕ) (n : ℤ) :
    ((KT F).stage r).X n →ₗ[Coeff k I] Maps k I :=
  realize (E := endComplex F) (inc F) r (axes I) n

theorem columns_inj (r : ℕ) (n : ℤ) : Function.Injective (columnsMap F r n) :=
  realize_injective (E := endComplex F) (inc F) (inc_inj F) r _ n

theorem columns_range (r : ℕ) (n : ℤ) (t : Maps k I) :
    columns deg (axes I) n t ↔ t ∈ LinearMap.range (columnsMap F r n) :=
  realize_range (E := endComplex F) (inc F) deg (inc_range F) r (axes I) n t

theorem columns_d (r : ℕ) (n : ℤ) (x : ((KT F).stage r).X n) (z : Approx k I) :
    columnsMap F r (n+1) (((KT F).stage r).d n x) z =
      DDelta F (columnsMap F r n x z) - twist n (columnsMap F r n x (approxD F r z)) :=
  realize_d (E := endComplex F) (inc F) (DDelta F) (inc_d F) r (axes I) n x z

theorem columns_transition (r : ℕ) (n : ℤ) (x : ((KT F).stage (r+1)).X n) (z : Approx k I) :
    columnsMap F r n (((KT F).down r).app n x) z = columnsMap F (r+1) n x (up k I z) :=
  realize_transition (E := endComplex F) (inc F) r (axes I) n x z

theorem columns_unit (r : ℕ) (n : ℤ) (x : (endComplex F).X n) :
    columnsMap F r n (((unitK F).leg r).app n x) = x.val.comp (aug k I) :=
  realize_entry (E := endComplex F) (inc F) r (axes I) n x

#print axioms approx_curvature
#print axioms advance_chain
#print axioms inc_d
#print axioms columns_range
#print axioms columns_d
#print axioms columns_transition
#print axioms columns_unit

end
end HigherReconstruction.DiagonalHom

