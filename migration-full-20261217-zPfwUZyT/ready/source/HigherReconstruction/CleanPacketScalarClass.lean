import HigherReconstruction.KoszulActualScalar
import HigherReconstruction.DiagonalSelectedFullKoszul

/-! The actual pointed full-packet Taylor unary class is preserved by the
same ordinary Koszul scalar map, for CLEAN rather than Deep columns. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SideData
open Characteristic.K.HExt DiagonalClasses BarTriangular BarVariation BarCoderivation
open scoped TensorProduct
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {I : Type w} [Fintype I] [DecidableEq I]
variable {J : ℤ → Type} [∀ n, Fintype (J n)]
variable {D : SideData k I false J} {m : Ops k (Sigma J)}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6000

theorem FullValid.image_scalar (v : D.FullValid m) (hm : Minimal (susp J) m)
    (n : ℤ) (j : J n) :
    let q := (fullValid_iff D m (algebraMap k K)).mpr v
    let hq : Minimal (susp J) (ops (algebraMap k K) m) :=
      (minimal_iff (algebraMap k K) ..).mpr hm
    cohomExt (K:=K) v.clean n ((1 : K) ⊗ₜ[k] v.morphism.image hm n j) =
      q.morphism.image hq n j := by
  intro q hq
  let a := (v.morphism.cycle_exists hm n j).choose
  let c := (q.morphism.cycle_exists hq n j).choose
  change cohomExt (K:=K) v.clean n ((1 : K) ⊗ₜ[k] cls (model D.b false).c n a) =
    cls (model (columns (algebraMap k K) D.b) false).c n c
  rw [cohomExt_cls,one_smul]
  congr 1
  apply Subtype.ext
  apply into_inj (columns (algebraMap k K) D.b) false n
  have ha := (v.morphism.cycle_exists hm n j).choose_spec
  have hc := (q.morphism.cycle_exists hq n j).choose_spec
  change into D.b false n a.val = D.out [⟨n,j⟩] at ha
  change into (columns (algebraMap k K) D.b) false n c.val =
    flat (algebraMap k K) I (D.out [⟨n,j⟩]) at hc
  rw [hc,← ha]
  exact Prod.ext rfl (map_zero (endom (algebraMap k K) I)).symm

#print axioms FullValid.image_scalar
end HigherReconstruction.ContactDescent.Small.SideData
