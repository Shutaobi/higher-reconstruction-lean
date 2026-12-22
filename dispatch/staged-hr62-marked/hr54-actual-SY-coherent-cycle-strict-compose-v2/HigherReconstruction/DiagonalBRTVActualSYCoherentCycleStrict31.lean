import HigherReconstruction.DiagonalBRTVActualSYReferenceSingularity31
import HigherReconstruction.DiagonalBRTVCWOmegaCupOrdinaryFull31

/-! Strict composition and unit for the actual ordinary stalk Θ, on
the original full singular Yoneda cochains before any passage to H⁰. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31

open CategoryTheory DiagonalTower
open StalkBounded
open BoundedSingularHom (thetaCycle)
open BoundedSingularPostStage (post_singular_theta31 postLimit31)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : Coh R}
local notation "T" => actualSYTable31 k (R:=R)

theorem actualSYCoherentCycle_comp_val31 (f : A.M →ₗ[R] B.M) (g : B.M →ₗ[R] C.M) :
    (T).m (rfl : (0:ℤ)+0=0) (actualSYCoherentCycle31 k g).val (actualSYCoherentCycle31 k f).val =
      (actualSYCoherentCycle31 k (g.comp f)).val := by
  let F := OriginalCohCat31.stalkFunctor31 R
  let u : (⟨A⟩ : OriginalCohCat31 R) ⟶ ⟨B⟩ := f
  let v : (⟨B⟩ : OriginalCohCat31 R) ⟶ ⟨C⟩ := g
  have e : Chain.comp (StalkComplex.morphism g) (StalkComplex.morphism f) =
      StalkComplex.morphism (g.comp f) := (F.map_comp u v).symm
  have a := actualSYTableM31_apply k (A:=object A) (B:=object B) (C:=object C)
    (rfl : (0:ℤ)+0=0) (actualSYCoherentCycle31 k g).val (actualSYCoherentCycle31 k f).val
  have b := boundedCupFull_postTheta31 k (A:=object A) (B:=object B) (C:=object C) 0
    (actualSYCoherentCycle31 k f).val (StalkComplex.morphism g)
  have c := post_singular_theta31 k (A:=object A) (B:=object B) (C:=object C)
    (StalkComplex.morphism f) (StalkComplex.morphism g)
  exact (a.trans b).trans
    (c.trans (congrArg (fun z => (thetaCycle k (A:=object A) (B:=object C) z).val) e))

theorem actualSYCoherentCycle_id_val31 (A : Coh R) :
    (actualSYCoherentCycle31 k (A:=A) (B:=A) LinearMap.id).val = (T).id (object A) := by
  have e : StalkComplex.morphism (M:=A) (N:=A) LinearMap.id =
      Chain.id (object A).cochain :=
    (OriginalCohCat31.stalkFunctor31 R).map_id (⟨A⟩ : OriginalCohCat31 R)
  exact congrArg (fun z => (thetaCycle k (A:=object A) (B:=object A) z).val) e

#print axioms actualSYCoherentCycle_comp_val31
#print axioms actualSYCoherentCycle_id_val31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
