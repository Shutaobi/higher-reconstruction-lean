import HigherReconstruction.DiagonalBRTVQuotientModel
import HigherReconstruction.DiagonalBRTVSYStalkStalkBounded
import HigherReconstruction.DiagonalAcyclic
import HigherReconstruction.DiagonalCohomology

/-!
One actual bounded acyclic source with an already specified object in
the existing target: the stalk of the zero coherent module. Its target
identity has a primitive, but the projection does not choose one.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
open PointRecovery.Morita (Category)
open DiagonalClasses (cycles cls exacts)
universe u
variable {R : Type u} [CommRing R]

omit [CommRing R] in
private theorem zeroModuleSubsingleton : Subsingleton (Fin 0 → R) :=
  ⟨fun _ _ => funext (fun i => Fin.elim0 i)⟩

def zeroCoherent31 (R : Type u) [CommRing R] : Coh R where
  M := Fin 0 → R
  finite := by
    letI : Subsingleton (Fin 0 → R) := zeroModuleSubsingleton
    exact Module.Finite.of_surjective (0 : R →ₗ[R] (Fin 0 → R))
      (fun y => ⟨0, Subsingleton.elim _ y⟩)

theorem boundedSubsingletonStalk_acyclic31 (M : Coh R) (hs : Subsingleton M.M) :
    DiagonalEnriched.Acyclic (SYStalk.StalkBounded.object M).cochain := by
  intro n x _
  have hs' : Subsingleton ((SYStalk.StalkBounded.object M).cochain.X (n+1)) := by
    change Subsingleton ((SYStalk.StalkComplex.single M).X (n+1))
    by_cases hn : n+1=0
    · rw [hn]
      exact hs
    · exact SYStalk.StalkComplex.nonzero_degree_trivial M (n+1) hn
  letI := hs'
  exact ⟨0, (map_zero _).trans (Subsingleton.elim _ _)⟩

theorem zeroStalk_acyclic31 :
    DiagonalEnriched.Acyclic (SYStalk.StalkBounded.object (zeroCoherent31 R)).cochain :=
  boundedSubsingletonStalk_acyclic31 (zeroCoherent31 R) zeroModuleSubsingleton

variable {k : Type u} [Field k] [Algebra k R] {S : Category.{u,u,u+1} k}
variable (P : Projection R S)

theorem subsingletonStalk_target_primitive_exists31 (M : Coh R) (hs : Subsingleton M.M) :
    ∃ h : (S.dg.hom (P.atModule M) (P.atModule M)).X (-1),
      (S.dg.hom (P.atModule M) (P.atModule M)).d (-1) h = S.dg.id (P.atModule M) := by
  letI := hs
  let U := P.atModule M
  let D := S.dg.hom U U
  let z : cycles D 0 := ⟨S.dg.id U, S.dg.closed U⟩
  have hid : (LinearMap.id : M.M →ₗ[R] M.M) = 0 := LinearMap.ext (fun x => Subsingleton.elim _ _)
  have hc : S.dg.ident U = 0 := by
    calc
      _ = P.fromMap (M:=M) (N:=M) (LinearMap.id : M.M →ₗ[R] M.M) := (P.one M).symm
      _ = _ := by rw [hid, map_zero]
  have hz : cls D 0 z = 0 := hc
  have hh : z ∈ exacts D 0 := (Submodule.Quotient.mk_eq_zero (exacts D 0)).mp hz
  have hb : S.dg.id U ∈ DiagonalEnriched.boundaries D 0 := hh
  let y : D.X ((-1:ℤ)+1) := by
    change (S.dg.hom U U).X 0
    exact S.dg.id U
  have hy : y ∈ DiagonalEnriched.boundaries D ((-1:ℤ)+1) := by
    change S.dg.id U ∈ DiagonalEnriched.boundaries D 0
    exact hb
  obtain ⟨h, hh⟩ := (DiagonalEnriched.boundary_at (D:=D) (n:=(-1:ℤ)) y).mp hy
  refine ⟨h, ?_⟩
  change D.d (-1) h = y
  exact hh

theorem zeroStalk_target_primitive_exists31 :
    ∃ h : (S.dg.hom (P.atModule (zeroCoherent31 R)) (P.atModule (zeroCoherent31 R))).X (-1),
      (S.dg.hom (P.atModule (zeroCoherent31 R)) (P.atModule (zeroCoherent31 R))).d (-1) h =
        S.dg.id (P.atModule (zeroCoherent31 R)) :=
  subsingletonStalk_target_primitive_exists31 P (zeroCoherent31 R) zeroModuleSubsingleton

#print axioms zeroStalk_acyclic31
#print axioms subsingletonStalk_target_primitive_exists31
#print axioms zeroStalk_target_primitive_exists31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Projection
end
