import HigherReconstruction.DiagonalDoubledProbe

/-!
# The two rows of Φ(addAxis V)

Unlike the suspension comparison, this is a degree renumbering without
a sign on the differential. It identifies the underlying complex with
the dual factor used in the direct Čech system.
-/
namespace HigherReconstruction.DiagonalDualProbe
noncomputable section
open FormalDiagonalHessian DiagonalDual DiagonalRight DiagonalCurved DiagonalRect DiagonalWeights
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
    {M : Type u} [AddCommGroup M] [Module (Periodic A) M] [Module A M]
    [IsScalarTower A (Periodic A) M]
variable (V : Object A (Periodic A) M p) (a : A) (U : Probe A p)

def upper (t : ℤ) :
    (hom U.obj (addAxis V a)).X t →ₗ[A] (hom U.obj V).X t where
  toFun z := ⟨(LinearMap.fst _ _ _).comp z.val,fun m x hx => (z.property m x hx).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lower (t m : ℤ) (e : m+1=t) :
    (hom U.obj (addAxis V a)).X t →ₗ[A] (hom U.obj V).X m where
  toFun z := ⟨(LinearMap.snd _ _ _).comp z.val,by
    intro q x hx
    have h : (z.val x).2 ∈ V.part (q+t-1) := (z.property q x hx).2
    rwa [show q+t-1=q+m by omega] at h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rows_iso (t m : ℤ) (e : m+1=t) :
    Function.Bijective ((upper V a U t).prod (lower V a U t m e)) := by
  constructor
  · intro x y h
    change (upper V a U t x, lower V a U t m e x) =
      (upper V a U t y, lower V a U t m e y) at h
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    exact Prod.ext (DFunLike.congr_fun (congrArg Subtype.val (Prod.mk.inj h).1) z)
      (DFunLike.congr_fun (congrArg Subtype.val (Prod.mk.inj h).2) z)
  · rintro ⟨x,y⟩
    have h : x.val.prod y.val ∈ homPart U.obj (addAxis V a) t := by
      intro q z hz
      refine ⟨x.property _ _ hz,?_⟩
      change y.val z ∈ V.part (q+t-1)
      rw [show q+t-1=q+m by omega]
      exact y.property _ _ hz
    exact ⟨⟨_,h⟩,rfl⟩

theorem upper_d (t : ℤ) (z : (hom U.obj (addAxis V a)).X t) :
    upper V a U (t+1) ((hom U.obj (addAxis V a)).d t z) =
      (hom U.obj V).d t (upper V a U t z) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (((hom U.obj (addAxis V a)).d t z).val x).1 = _
  rw [hom_apply,hom_apply]
  unfold twist
  split <;> rfl

theorem lower_d (m : ℤ) (z : (hom U.obj (addAxis V a)).X (m+1)) :
    lower V a U (m+1+1) (m+1) rfl ((hom U.obj (addAxis V a)).d (m+1) z) =
      a • upper V a U (m+1) z - (hom U.obj V).d m (lower V a U (m+1) m rfl z) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (((hom U.obj (addAxis V a)).d (m+1) z).val x).2 =
    a • (z.val x).1 - ((hom U.obj V).d m (lower V a U (m+1) m rfl z)).val x
  rw [hom_apply,hom_apply,twist_succ]
  change algebraMap A (Periodic A) a • (z.val x).1 - V.D (z.val x).2 -
    (-twist m (z.val (U.obj.D x))).2 =
    a • (z.val x).1 - (V.D (z.val x).2 - twist m (z.val (U.obj.D x)).2)
  rw [IsScalarTower.algebraMap_smul]
  unfold twist
  split <;> simp only [Prod.snd_neg] <;> abel

#print axioms rows_iso
#print axioms upper_d
#print axioms lower_d
end
end HigherReconstruction.DiagonalDualProbe
