import HigherReconstruction.SemilinearExterior
import HigherReconstruction.KoszulWick

/-!
# Projecting Wick products on a specified set of exterior letters

Only the chosen letters need respect contractions. The specialization
of a corrected Hessian row does not see arbitrary creation directions.
-/
namespace HigherReconstruction.DiagonalWick
noncomputable section
open CompletedDiagonalOperators KoszulWick
variable {R T V W : Type*} [CommRing R] [CommRing T]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module T W]

inductive Word (U : V → Prop) : E R V → Prop where
  | coeff (r : R) : Word U (algebraMap R (E R V) r)
  | add {x y} : Word U x → Word U y → Word U (x+y)
  | smul (r : R) {x} : Word U x → Word U (r • x)
  | wedge (v : V) {x} : U v → Word U x → Word U (ExteriorAlgebra.ι R v * x)

namespace Word
variable {U : V → Prop} {x y : E R V}

theorem zero : Word U (0 : E R V) := by simpa using (coeff (R := R) (U := U) 0)

theorem neg (hx : Word U x) : Word U (-x) := by simpa using smul (-1 : R) hx

theorem sub (hx : Word U x) (hy : Word U y) : Word U (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem stable_c (hx : Word U x) (a : Module.Dual R V) : Word U (c a x) := by
  induction hx with
  | coeff r => rw [c,CliffordAlgebra.contractLeft_algebraMap]; exact zero
  | add _ _ h k => rw [map_add]; exact h.add k
  | smul r _ h => rw [map_smul]; exact smul _ h
  | wedge v hv hx h =>
    rw [c,CliffordAlgebra.contractLeft_ι_mul]
    exact (smul _ hx).sub (wedge v hv h)

theorem stable_sign (hx : Word U x) : Word U (sign x) := by
  induction hx with
  | coeff r => rw [AlgHom.commutes]; exact coeff _
  | add _ _ h k => rw [map_add]; exact h.add k
  | smul r _ h => rw [map_smul]; exact smul _ h
  | wedge v hv _ h =>
    rw [map_mul,CliffordAlgebra.involute_ι,neg_mul]
    exact (wedge v hv h).neg

theorem stable_signed (hx : Word U x) (a : Module.Dual R V) : Word U (signed a x) :=
  hx.stable_sign.stable_c a

theorem image (f : T →+* R) (g : W →ₛₗ[f] V) (h : ∀ w, U (g w)) (z : E T W) :
    Word U (SemilinearExterior.map f g z) := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => rw [SemilinearExterior.map_coefficient]; exact coeff _
  | add x y hx hy => rw [map_add]; exact hx.add hy
  | ι_mul x v hx =>
    change Word U (SemilinearExterior.map f g (ExteriorAlgebra.ι T v * x))
    rw [map_mul,SemilinearExterior.map_ι]
    exact wedge _ (h v) hx

variable (f : R →+* T) (g : V →ₛₗ[f] W)
theorem project_c (a : Module.Dual R V) (b : Module.Dual T W)
    (h : ∀ v, U v → b (g v) = f (a v)) (hx : Word U x) :
    SemilinearExterior.map f g (c a x) = c b (SemilinearExterior.map f g x) := by
  induction hx with
  | coeff r =>
    simp only [c,CliffordAlgebra.contractLeft_algebraMap,SemilinearExterior.map_coefficient,map_zero]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | smul r _ h => rw [map_smul,SemilinearExterior.map_scalar,h,SemilinearExterior.map_scalar,map_smul]
  | wedge v hv _ ih =>
    simp only [c,CliffordAlgebra.contractLeft_ι_mul,map_sub,map_mul,
      SemilinearExterior.map_scalar,SemilinearExterior.map_ι,h v hv,ih]

theorem project_sign (hx : Word U x) :
    SemilinearExterior.map f g (sign x) = sign (SemilinearExterior.map f g x) := by
  induction hx with
  | coeff r => rw [AlgHom.commutes,SemilinearExterior.map_coefficient,AlgHom.commutes]
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | smul r _ h => rw [map_smul,SemilinearExterior.map_scalar,h,SemilinearExterior.map_scalar,map_smul]
  | wedge v _ _ ih =>
    rw [map_mul,CliffordAlgebra.involute_ι,map_mul,map_neg,ih,map_mul,
      SemilinearExterior.map_ι,map_mul,CliffordAlgebra.involute_ι]

#print axioms stable_c
#print axioms image
#print axioms project_c
#print axioms project_sign
end Word
end
end HigherReconstruction.DiagonalWick
