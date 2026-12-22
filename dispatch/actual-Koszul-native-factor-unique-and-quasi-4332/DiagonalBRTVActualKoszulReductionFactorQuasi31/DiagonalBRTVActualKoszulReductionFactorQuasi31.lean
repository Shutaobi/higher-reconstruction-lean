import HigherReconstruction.DiagonalBRTVActualKoszulReductionFactor31
import HigherReconstruction.DiagonalBRTVActualKoszulQuasiReflection31

/-! Uniqueness and naturality of genuine strict-arrow factorization
through the literal reduction unit. When that unit and the given
strict arrow are quasi, the actual descended R-arrow is quasi. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower BoundedCoh KoszulBounded31 CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {A : KoszulBounded31 F} {B C : BoundedCoh R}

theorem nativeKoszulReductionUnit_cancel31
    (g h : nativeKoszulReductionBoundedR31 s A ⟶ B)
    (e : nativeKoszulReductionUnit31 s A ≫ nativeKoszulHom31 s g =
      nativeKoszulReductionUnit31 s A ≫ nativeKoszulHom31 s h) : g=h := by
  have hr (i : ℤ) (y : (nativeKoszulReductionBoundedR31 s A).cochain.X i) :
      g.app i y = h.app i y := by
    obtain ⟨x,rfl⟩ := nativeKoszulReductionUnit_surj31 s A i y
    exact congrArg (fun m : A ⟶ nativeKoszulObj31 s B => m.val.app i x) e
  cases g with
  | mk g hg =>
    cases h with
    | mk h hh =>
      have e' : g=h := funext (fun i => LinearMap.ext (hr i))
      cases e'
      rfl

theorem nativeKoszulReductionFactor_comp31
    (f : A ⟶ nativeKoszulObj31 s B) (g : B ⟶ C) :
    nativeKoszulReductionFactor31 s (f ≫ nativeKoszulHom31 s g) =
      nativeKoszulReductionFactor31 s f ≫ g := by
  apply nativeKoszulReductionUnit_cancel31 s
  have hcomp : nativeKoszulHom31 s (nativeKoszulReductionFactor31 s f ≫ g) =
      nativeKoszulHom31 s (nativeKoszulReductionFactor31 s f) ≫ nativeKoszulHom31 s g :=
    (nativeKoszulFunctor31 s).map_comp _ _
  rw [nativeKoszulReductionFactor_read31,hcomp,← Category.assoc,nativeKoszulReductionFactor_read31]

theorem nativeKoszulReductionFactor_quasi31 (f : A ⟶ nativeKoszulObj31 s B)
    (hη : quasi31 F (nativeKoszulReductionUnit31 s A)) (hf : quasi31 F f) :
    quasiIso R (nativeKoszulReductionFactor31 s f) := by
  let η := nativeKoszulReductionUnit31 s A
  let r := nativeKoszulReductionFactor31 s f
  let Q := q31 F
  letI : IsIso (Q.map η) := q31_inverts (F:=F) η hη
  letI : IsIso (Q.map f) := q31_inverts (F:=F) f hf
  have he : Q.map (nativeKoszulHom31 s r) = inv (Q.map η) ≫ Q.map f := by
    calc
      _ = inv (Q.map η) ≫ (Q.map η ≫ Q.map (nativeKoszulHom31 s r)) :=
        (IsIso.inv_hom_id_assoc _ _).symm
      _ = _ := by rw [← Q.map_comp,nativeKoszulReductionFactor_read31]
  have hIso : IsIso (Q.map (nativeKoszulHom31 s r)) := by
    rw [he]
    infer_instance
  exact (nativeKoszulFunctor_quasi_iff31 s r).mp
    ((nativeKoszul_q31_isIso_iff_quasi31 F (nativeKoszulHom31 s r)).mp hIso)

#print axioms nativeKoszulReductionUnit_cancel31
#print axioms nativeKoszulReductionFactor_comp31
#print axioms nativeKoszulReductionFactor_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
