import HigherReconstruction.D5GeoCechMarkedSpecialize
import HigherReconstruction.D5GeoCechColumnFrame
import HigherReconstruction.HDMarks

/-! Specialize the strict marked reduction at the actual parameter t. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Edge Disk GenericDoubleRoot Singular Affine Cech BalancedModel
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars
universe u
variable {K : Type u} [Field K] [CharZero K] {c : K}
variable {Γ Δ P Q L : Type u} [Ring Γ] [Algebra (Local.BaseRing c) Γ]
  [Ring Δ] [Algebra (centralRing K) Δ] [Ring P] [Algebra (Local.BaseRing c) P]
  [AddCommGroup Q] [Module (Local.BaseRing c) Q] [AddCommGroup L] [Module (Local.BaseRing c) L]
  (p : Time.MarkedSpecialization (Γ:=Γ) (Δ:=Δ) (timeMap c))
  (i : Γ →ₐ[Local.BaseRing c] P) (d : P →ₗ[Local.BaseRing c] Q)
  (g : Q →ₗ[Local.BaseRing c] L)
  (v : Option V → Γ) (idem : ∀ j, v j * v j = v j)
  (A : V → Type u) [∀ j, AddCommGroup (A j)] [∀ j, Module (centralRing K) (A j)]

set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 400000

include idem in
/-- The only geometric comparison of an individual column is now at the
marked central algebra, with exact images of both idempotents. -/
theorem onColumns_of_reduction
    (inj : Function.Injective i) (h : Function.Exact i.toLinearMap d) (e : Function.Exact d g)
    (r₀ : Time.Regular (Local.time c) Q) (r₁ : Time.Regular (Local.time c) L)
    (frame : ∀ j, Nonempty (Time.fixed (R:=centralRing K) (p.red (v (some j))) (p.red (v none))
      ≃ₗ[centralRing K] A j)) :
    OnColumns (c:=c) d (fun j => i (v j)) A := by
  intro j
  obtain ⟨w,hw⟩ := Time.markedToCentre (a:=v (some j)) (b:=v none)
    (idem (some j)) (idem none) h (timeMap c) inj e r₀ r₁ (p.columnMap (v (some j)) (v none))
    (p.column_onto (v (some j)) (v none) (idem (some j)) (idem none))
    (p.column_kernel (v (some j)) (v none) (idem (some j)) (idem none))
  obtain ⟨f⟩ := frame j
  exact ⟨w.trans f⟩

include idem in
theorem onColumns_of_split
    {X : Type u} [AddCommGroup X] [Module (centralRing K) X]
    (red : Time.MarkedSpecialization (Γ:=Γ) (Δ:=Module.End (centralRing K) X) (timeMap c))
    (j₀ : centralRing K →ₗ[centralRing K] X) (p₀ : X →ₗ[centralRing K] centralRing K)
    (j : ∀ k, A k →ₗ[centralRing K] X) (p : ∀ k, X →ₗ[centralRing K] A k)
    (h₀ : p₀.comp j₀ = LinearMap.id) (h₁ : ∀ k, (p k).comp (j k) = LinearMap.id)
    (mark₀ : red.red (v none) = j₀.comp p₀)
    (mark₁ : ∀ k, red.red (v (some k)) = (j k).comp (p k))
    (inj : Function.Injective i) (h : Function.Exact i.toLinearMap d) (e : Function.Exact d g)
    (r₀ : Time.Regular (Local.time c) Q) (r₁ : Time.Regular (Local.time c) L) :
    OnColumns (c:=c) d (fun k => i (v k)) A := by
  apply onColumns_of_reduction red i d g v idem A inj h e r₀ r₁
  intro k
  rw [mark₀,mark₁]
  exact ⟨Time.columnFrame j₀ p₀ (j k) (p k) h₀ (h₁ k)⟩

#print axioms onColumns_of_split

#print axioms onColumns_of_reduction
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
