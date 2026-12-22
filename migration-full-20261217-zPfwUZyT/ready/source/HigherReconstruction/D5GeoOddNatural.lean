import HigherReconstruction.D5GeoOddSyzygy

/-!
A canonical comparison of two ordinary presentations:
Ext¹(M,M) = coker(Hom(P₀,M) → Hom(ΩM,M)) and
stable Hom(M,ΩM). Its two coordinates are the two components of one
closed odd chain map. Thus left and right actions are not interchanged.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Fibre
open FiniteQuotient FiniteQuotient.Recognition.Periodic Parity
universe u

variable {K S R M N : Type u} [Field K] [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n}
set_option maxHeartbeats 1100000

namespace Frame
variable (U : Frame F M) (V : Frame F.turn N) [Algebra K S]
variable [Algebra K R] [Module K M] [IsScalarTower K R M] [IsScalarTower K S M]

variable [IsScalarTower K S R]
open Through


def extStable : U.ExtOne ≃ₗ[K] StableHom R M U.syz :=
  (U.extClasses K).equiv (U.oddClasses U.opposite K)

theorem extStable_apply (x : F.ZU K) :
    U.extStable (K:=K) ((U.extClasses K).q x)=(U.oddClasses U.opposite K).q x :=
  Classes.equiv_apply _ _ _

theorem extStable_matrix (x : F.ZU K) :
    U.extStable (K:=K) (U.part (U.opposite.oddAct U (F.switchOdd x))) =
      (nulls R M U.syz).mkQ (U.oddAct U.opposite x) := U.extStable_apply x

theorem extStable_left (z : F.ZE K) (x : F.ZU K) :
    U.extStable (K:=K) (U.part ((U.act z).comp (U.opposite.oddAct U (F.switchOdd x)))) =
      (nulls R M U.syz).mkQ ((U.opposite.act (rotate z)).comp (U.oddAct U.opposite x)) := by
  rw [←U.ext_left,U.extStable_apply,odd_left]

theorem extStable_right (z : F.ZE K) (x : F.ZU K) :
    U.extStable (K:=K) (U.part ((U.opposite.oddAct U (F.switchOdd x)).comp (U.opposite.act (rotate z)))) =
      (nulls R M U.syz).mkQ ((U.oddAct U.opposite x).comp (U.act z)) := by
  rw [←U.ext_right,U.extStable_apply,odd_right]

theorem extStable_lift (z : F.ZE K) (x : F.ZU K)
    {g : Module.End R (Fin n → R)} {a : Module.End R U.syz}
    (e : U.cover.p.comp g=(U.act z).comp U.cover.p)
    (lift : g.comp U.cover.i=U.cover.i.comp a) :
    U.extStable (K:=K) (U.part ((U.opposite.oddAct U (F.switchOdd x)).comp a)) =
      (nulls R M U.syz).mkQ ((U.oddAct U.opposite x).comp (U.act z)) := by
  obtain ⟨g',e',l'⟩ := U.syz_lift z
  rw [U.precompose_unique (e.trans e'.symm) lift l',U.extStable_right]


end Frame
end Fibre
end HigherReconstruction.D5Contact.Formal.Geometry
