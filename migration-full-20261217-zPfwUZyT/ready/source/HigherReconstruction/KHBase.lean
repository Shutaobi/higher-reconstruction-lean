import HigherReconstruction.KGEnd
import HigherReconstruction.DiagonalBRTVStrict
import HigherReconstruction.D5GeoSuperSheets

/-! Choose the actual two finite free modules and preserve the odd-to-even cokernel. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open PointRecovery.Morita PointRecovery.Morita.Z2 DiagonalRight DiagonalRect
open HHPrimitive Roll Unroll
universe u v
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 170000
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] {m n : ℕ} {f : S}
  {i j l : ℤ}
variable (F : MF S f m n)

def finite : FiniteMF S f where
  E := Fin n → S
  O := Fin m → S
  d₀ := F.d₀
  d₁ := F.d₁
  even := LinearMap.ext F.d₁₀
  odd := LinearMap.ext F.d₀₁

abbrev basis (S : Type u) [CommRing S] (m : ℕ) := Pi.basisFun S (Fin m)

abbrev X : Probe S (AddMonoidAlgebra.single 1 f) := (finite F).real (basis S n) (basis S m)

def cok : Fold.cok (X F) ≃ₗ[S] ((Fin n → S) ⧸ LinearMap.range F.d₁) := by
  let E := (finite F).unpackE (basis S n) (basis S m)
  let O := (finite F).unpackO (basis S n) (basis S m)
  refine Submodule.Quotient.equiv _ _ E ?_
  erw [← LinearMap.range_comp]
  refine (congrArg LinearMap.range (show E.toLinearMap.comp (Fold.d₁ (X F)) =
      F.d₁.comp O.toLinearMap from LinearMap.ext ((finite F).d₁_apply _ _))).trans ?_
  exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range O)

abbrev Mat (S : Type u) (m n : ℕ) := Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) S

abbrev table (S : Type u) [CommRing S] (m n : ℕ) : Ambient S m n ≃ₗ[S] Mat S m n :=
  LinearMap.toMatrix ((basis S n).prod (basis S m)) ((basis S n).prod (basis S m))

theorem table_pack (a : E S m n) (b : U S m n) :
    table S m n (pack (a,b)) = Matrix.fromBlocks
      (LinearMap.toMatrix (basis S n) (basis S n) a.1)
      (LinearMap.toMatrix (basis S m) (basis S n) b.2)
      (LinearMap.toMatrix (basis S n) (basis S m) b.1)
      (LinearMap.toMatrix (basis S m) (basis S m) a.2) := by
  ext (x|x) (y|y) <;>
    simp [table,LinearMap.toMatrix_apply,pack,Module.Basis.prod_apply]
  all_goals
    have e {d : ℕ} (y : Fin d) : (Pi.single y (1:S) : Fin d → S) =
        (fun j => if j = y then 1 else 0) := by funext z; simp [Pi.single_apply]
    rw [e]

#print axioms cok
#print axioms table_pack

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
