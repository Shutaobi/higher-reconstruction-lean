import HigherReconstruction.DiagonalSection31ActualOddWordPhase31

/-! In a diagonal linear expansion, pull out exactly the original
Clifford sign on the specified finite word support, before reading any
particular analytic graph. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation
open HigherReconstruction.HHBarMap
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof (diagonal_forget)
variable {k A B : Type*} [Field k]

theorem liftedTaylorOddDecorated31 (g : A → ℤ) (h : B → ℤ) (δ : ℤ)
    (F : List B → Letters k B) (w : List (A × ℤ)) (z : Words k (B × ℤ))
    (hz : z ∈ Supported k (fun v => v.map (degreePeriod31 h) = w.map (degreePeriod31 g))) :
    taylor (lift true h h δ F) z = koszulSign k (cross true g w) •
      move true h (degree (wt true g) w + δ) (taylor F (diagonal forget z)) := by
  let D : Words k (B × ℤ) →ₗ[k] Letters k (B × ℤ) :=
    taylor (lift true h h δ F) -
      koszulSign k (cross true g w) •
        ((move true h (degree (wt true g) w + δ)).comp ((taylor F).comp (diagonal forget).toLinearMap))
  have hd : D z = 0 := by
    apply linear_kill D _ hz
    intro v hv
    obtain ⟨hs,hdeg⟩ := wordPhaseDegreePeriod31 g h w v hv
    simp only [D,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
      diagonal_forget,taylor_word]
    cases v with
    | nil => simp
    | cons a v =>
      change lift true h h δ F (a::v) - koszulSign k (cross true g w) •
        move true h (degree (wt true g) w + δ) (F ((a::v).map Prod.fst)) = 0
      rw [lift,hs,hdeg,sub_self]
  exact sub_eq_zero.mp hd

#print axioms liftedTaylorOddDecorated31
end HigherReconstruction.Characteristic.Unfold
