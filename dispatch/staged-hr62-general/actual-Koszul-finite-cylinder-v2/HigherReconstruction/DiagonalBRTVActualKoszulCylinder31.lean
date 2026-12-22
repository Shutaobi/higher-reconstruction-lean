import HigherReconstruction.DiagonalBRTVActualKoszulCone31
import HigherReconstruction.DiagonalBRTVActualKoszulProd31

/-! An actual finite bounded K(P,F)-cylinder. Its two inclusions into
A ⊕ Cone(id_A) have the same image under the actual native first
localization, because the literal projection is a quasi-isomorphism.
The argument is ordinary cancellation and does not presume the
localization is already additive or another model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}

def nativeKoszulCone_targetIn31 (f : A ⟶ B) : B ⟶ nativeKoszulCone31 f :=
  ⟨⟨fun _ => LinearMap.id.prod 0,fun i x => by
      change (B.base.cochain.d i x + f.val.app (i+1) 0,-A.base.cochain.d (i+1) 0) =
        (B.base.cochain.d i x,0)
      simp⟩,
    fun i x => by
      change (B.action.h i x,0) = (B.action.h i x,A.nativeKoszulShiftH31 1 i 0)
      exact Prod.ext rfl (map_zero _).symm⟩

theorem nativeKoszulProd_fst_quasi31 (h : DiagonalEnriched.Acyclic B.base.cochain) :
    Quasi (nativeKoszulProd_fst31 A B).val := by
  constructor
  · intro n y hy
    refine ⟨(y,0), Prod.ext hy ?_, 0, ?_⟩
    · change B.base.cochain.d (n+1) 0 = 0
      exact map_zero (B.base.cochain.d (n+1))
    · change y + A.base.cochain.d n 0 = y
      rw [map_zero,add_zero]
  · intro n x hx hxA
    obtain ⟨a,ha⟩ := hxA
    have hxB : B.base.cochain.d (n+1) x.2 = 0 := congrArg Prod.snd hx
    obtain ⟨b,hb⟩ := h n x.2 hxB
    exact ⟨(a,b),Prod.ext ha hb⟩

variable (A)

private theorem nativeKoszul_idQuasi31 : Quasi (Chain.id A.base.cochain) := by
  constructor
  · intro n y hy
    refine ⟨y,hy,0,?_⟩
    change y + A.base.cochain.d n 0 = y
    rw [map_zero,add_zero]
  · intro _ _ _ h
    exact h

theorem nativeKoszulConeId_acyclic31 :
    DiagonalEnriched.Acyclic (nativeKoszulCone31 (𝟙 A)).base.cochain := by
  change DiagonalEnriched.Acyclic (chainCone31 (𝟙 A.base)).cochain
  exact (chainCone31_acyclic_iff (𝟙 A.base)).mpr (nativeKoszul_idQuasi31 A)

def nativeKoszulCyl31 : KoszulBounded31 F :=
  nativeKoszulProd31 A (nativeKoszulCone31 (𝟙 A))

def nativeKoszulCylIn0_31 : A ⟶ nativeKoszulCyl31 A :=
  nativeKoszulProd_pair31 (𝟙 A) (nativeKoszulZero31 (A:=A) (B:=nativeKoszulCone31 (𝟙 A)))

def nativeKoszulCylIn1_31 : A ⟶ nativeKoszulCyl31 A :=
  nativeKoszulProd_pair31 (𝟙 A) (nativeKoszulCone_targetIn31 (𝟙 A))

def nativeKoszulCylProj31 : nativeKoszulCyl31 A ⟶ A :=
  nativeKoszulProd_fst31 A (nativeKoszulCone31 (𝟙 A))

theorem nativeKoszulCylIn0_proj31 : nativeKoszulCylIn0_31 A ≫ nativeKoszulCylProj31 A = 𝟙 A := by
  apply hom_ext31
  intro i x
  rfl

theorem nativeKoszulCylIn1_proj31 : nativeKoszulCylIn1_31 A ≫ nativeKoszulCylProj31 A = 𝟙 A := by
  apply hom_ext31
  intro i x
  rfl

theorem nativeKoszulCylProj_quasi31 : quasi31 F (nativeKoszulCylProj31 A) :=
  nativeKoszulProd_fst_quasi31 (A:=A) (nativeKoszulConeId_acyclic31 A)

theorem nativeKoszulCylIns_equal_after_q31 :
    (q31 F).map (nativeKoszulCylIn0_31 A) = (q31 F).map (nativeKoszulCylIn1_31 A) := by
  let Q := q31 F
  let p := nativeKoszulCylProj31 A
  letI : IsIso (Q.map p) := q31_inverts (F:=F) p (nativeKoszulCylProj_quasi31 A)
  apply (cancel_mono (Q.map p)).mp
  change Q.map (nativeKoszulCylIn0_31 A) ≫ Q.map p =
    Q.map (nativeKoszulCylIn1_31 A) ≫ Q.map p
  rw [← Q.map_comp,← Q.map_comp,nativeKoszulCylIn0_proj31,nativeKoszulCylIn1_proj31]

#print axioms nativeKoszulCone_targetIn31
#print axioms nativeKoszulProd_fst_quasi31
#print axioms nativeKoszulCylProj_quasi31
#print axioms nativeKoszulCylIns_equal_after_q31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
