import HigherReconstruction.DiagonalBRTVLiteralFixedStableRowsTopConnectingQAc21
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjectionPerfect31

/-! Invert the same top connecting roof after qPerf using the already
fixed projective J'. The exact 7115 cone criterion is used at j',
not at U and not at a replacement suspension. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalFixedStableRowsTopSourceProjection_perfect21 [Module.Projective R J'.M] :
    (perfectCone31 R) (literalFixedStableRowsTopSourceProjection21 s J' S' top) := by
  let j : object (s.entryCok Q.down) ⟶ object J' :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i
  have hJ : NativeBoundedProjective31 (object J') := by
    intro i
    by_cases hi : i = 0
    · subst i
      exact inferInstanceAs (Module.Projective R J'.M)
    · letI : Subsingleton ((object J').cochain.X i) :=
        SYStalk.StalkComplex.nonzero_degree_trivial J' i hi
      refine Module.projective_def'.mpr ⟨0, ?_⟩
      apply LinearMap.ext
      intro x
      exact Subsingleton.elim _ _
  change (perfectCone31 R) (actualNativeChainConeSourceProjection31 j)
  exact actualNativeChainConeSourceProjection_perfect31 j hJ

theorem literalFixedStableRowsTopConnecting_qPerfIsIso21 [Module.Projective R J'.M] :
    IsIso ((qPerf31 R).map (literalFixedStableRowsTopConnectingQAc21 s J' S' top).1) := by
  let J : BoundedCoh R := ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i
  let X : BoundedCoh R := nativeShift31 (object (s.entryCok Q.down)) 1
  let ε : J ⟶ object S' := literalFixedStableRowsTopStalkProjection21 s J' S' top
  let p : J ⟶ X := literalFixedStableRowsTopSourceProjection21 s J' S' top
  let F₀ := qPerf31 R
  let d : (qAc R).obj (object S') ⟶ (qAc R).obj X :=
    (literalFixedStableRowsTopConnectingQAc21 s J' S' top).1
  letI : IsIso ((qAc R).map ε) := qAc_inverts (R:=R) ε
    (literalFixedStableRowsTopStalkProjection_quasi21 s J' S' top)
  letI : IsIso (F₀.map ((qAc R).map p)) :=
    qPerf31_inverts_native p (literalFixedStableRowsTopSourceProjection_perfect21 s J' S' top)
  let e : F₀.obj ((qAc R).obj J) ≅ F₀.obj ((qAc R).obj (object S')) :=
    F₀.mapIso (asIso ((qAc R).map ε))
  let k : F₀.obj ((qAc R).obj J) ≅ F₀.obj ((qAc R).obj X) :=
    asIso (F₀.map ((qAc R).map p))
  have h₀ : (qAc R).map ε ≫ d = (qAc R).map p :=
    (literalFixedStableRowsTopConnectingQAc21 s J' S' top).2
  have h : e.hom ≫ F₀.map d = k.hom := by
    change F₀.map ((qAc R).map ε) ≫ F₀.map d = F₀.map ((qAc R).map p)
    calc
      _ = F₀.map ((qAc R).map ε ≫ d) := (Functor.map_comp F₀ ((qAc R).map ε) d).symm
      _ = _ := congrArg (fun f : (qAc R).obj J ⟶ (qAc R).obj X => F₀.map f) h₀
  have hd : F₀.map d = e.inv ≫ k.hom := by
    calc
      _ = e.inv ≫ (e.hom ≫ F₀.map d) := by
        symm
        rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
      _ = _ := congrArg
        (fun f : F₀.obj ((qAc R).obj J) ⟶ F₀.obj ((qAc R).obj X) => e.inv ≫ f) h
  change IsIso (F₀.map d)
  rw [hd]
  infer_instance

#print axioms literalFixedStableRowsTopSourceProjection_perfect21
#print axioms literalFixedStableRowsTopConnecting_qPerfIsIso21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
