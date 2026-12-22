import HigherReconstruction.HHBarStrictDG

/-!
# §4: functorial good truncation for arbitrary strict dg algebra maps

The hypotheses are the ordinary homogeneous chain algebra-map axioms,
not an assumed induced map on the quotient. The cutoff ideal maps to
the cutoff ideal even at the critical weight, by the chain equation.
-/
namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}



variable {A' A'' R' R'' Q' Q'' : Type u} [Ring R'] [Algebra k R'] [Ring R''] [Algebra k R'']
  [Ring Q'] [Algebra k Q'] [Ring Q''] [Algebra k Q'']
  {M' : Model k A' R'} {P' : DGSide M' Q'} {M'' : Model k A'' R''} {P'' : DGSide M'' Q''}
  {c b : ℤ}


namespace StrictDG
variable (F : StrictDG P.weight P.dQ P'.weight P'.dQ)
  (G : StrictDG P'.weight P'.dQ P''.weight P''.dQ) (c)


theorem discard_map : P.discard c ≤ (P'.discard c).comap F.alg.toLinearMap := by
  apply P.discard_le c
  · intro i hi x hx
    exact P'.drop_low c (F.grade hx) hi
  · intro x hx
    change F.alg (P.dQ x) ∈ P'.discard c
    rw [F.chain]
    exact P'.drop_edge c (F.grade hx)

noncomputable def projectLinear : P.Trunc c →ₗ[k] P'.Trunc c :=
  P.descend c ((P'.projCut c).toLinearMap.comp F.alg.toLinearMap) (fun x hx =>
    (P'.projCut_zero c (F.alg x)).mpr (F.discard_map c hx))

theorem projectLinear_mk (x : Q) :
    F.projectLinear c (P.projCut c x) = P'.projCut c (F.alg x) := rfl

theorem projectLinear_one : F.projectLinear c 1 = 1 := by
  rw [← map_one (P.projCut c),projectLinear_mk,map_one,map_one]

theorem projectLinear_mul (x y : P.Trunc c) :
    F.projectLinear c (x*y) = F.projectLinear c x * F.projectLinear c y := by
  obtain ⟨x,rfl⟩ := P.projCut_surj c x
  obtain ⟨y,rfl⟩ := P.projCut_surj c y
  rw [← map_mul,projectLinear_mk,projectLinear_mk,projectLinear_mk,map_mul,map_mul]

noncomputable def projectAlg : P.Trunc c →ₐ[k] P'.Trunc c :=
  AlgHom.ofLinearMap (F.projectLinear c) (F.projectLinear_one c) (F.projectLinear_mul c)

theorem projectAlg_mk (x : Q) :
    F.projectAlg c (P.projCut c x) = P'.projCut c (F.alg x) := rfl

noncomputable def project : StrictDG (P.truncW c) (P.truncD c) (P'.truncW c) (P'.truncD c) where
  alg := F.projectAlg c
  grade hx := by
    obtain ⟨x,hx0,rfl⟩ := P.trunc_repr c hx
    rw [projectAlg_mk]
    exact P'.trunc_mem c (F.grade hx0)
  chain x := by
    obtain ⟨x,rfl⟩ := P.projCut_surj c x
    rw [P.truncD_mk,projectAlg_mk,F.chain,projectAlg_mk,P'.truncD_mk]

theorem project_mk (x : Q) :
    (F.project c).alg (P.projCut c x) = P'.projCut c (F.alg x) := rfl

theorem project_square :
    (P.cutArrow c).thenMap (F.project c) = F.thenMap (P'.cutArrow c) :=
  StrictDG.ext (fun x => F.project_mk c x)

theorem project_unique
    (B : StrictDG (P.truncW c) (P.truncD c) (P'.truncW c) (P'.truncD c))
    (e : (P.cutArrow c).thenMap B = F.thenMap (P'.cutArrow c)) : B = F.project c := by
  apply StrictDG.ext
  intro y
  obtain ⟨x,rfl⟩ := P.projCut_surj c y
  exact congrArg (fun f => f.alg x) e

theorem project_ident (P : DGSide M Q) :
    (ident P.weight P.dQ).project c = ident (P.truncW c) (P.truncD c) := by
  apply StrictDG.ext
  intro y
  obtain ⟨x,rfl⟩ := P.projCut_surj c y
  rw [project_mk]
  rfl

theorem project_comp : (F.thenMap G).project c = (F.project c).thenMap (G.project c) := by
  apply StrictDG.ext
  intro y
  obtain ⟨x,rfl⟩ := P.projCut_surj c y
  change ((F.thenMap G).project c).alg (P.projCut c x) =
    (G.project c).alg ((F.project c).alg (P.projCut c x))
  rw [project_mk,project_mk,project_mk]
  rfl

variable {c}

theorem project_stage (h : c ≤ b) :
    (F.project c).thenMap (P'.stepArrow h) = (P.stepArrow h).thenMap (F.project b) := by
  apply StrictDG.ext
  intro y
  obtain ⟨x,rfl⟩ := P.projCut_surj c y
  change P'.cutMap h ((F.project c).alg (P.projCut c x)) =
    (F.project b).alg (P.cutMap h (P.projCut c x))
  rw [project_mk,cutMap_mk,cutMap_mk,project_mk]

#print axioms discard_map
#print axioms project
#print axioms project_unique
#print axioms project_comp
#print axioms project_stage
end StrictDG
end HigherReconstruction.HHBarMap.DGSide


