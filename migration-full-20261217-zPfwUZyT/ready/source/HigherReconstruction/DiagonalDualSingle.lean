import HigherReconstruction.DiagonalDoubledProbe
import HigherReconstruction.DiagonalRightClosure

/-!
# A dual axis at actual graded Hom, with its +1 generator

On the suspension of Hom(U,addAxis V a), write f=(x,y) in degree
n+1 and send it to (y,−x) in the ordinary cone in degree n. The same
formula works naturally under precomposition by arbitrary homogeneous
maps, with the differential sign checked explicitly.
-/

namespace HigherReconstruction.DiagonalDualProbe
noncomputable section
open FormalDiagonalHessian DiagonalDual DiagonalRight DiagonalCurved DiagonalRect DiagonalWeights
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
    {M : Type u} [AddCommGroup M] [Module (Periodic A) M] [Module A M]
    [IsScalarTower A (Periodic A) M]
variable (V : Object A (Periodic A) M p) (a : A) (U : Probe A p)

def swapRows (n : ℤ) : (hom U.obj (addAxis V a)).X (n+1) →ₗ[A]
    (hom U.obj V).X n × (hom U.obj V).X (n+1) where
  toFun z :=
    (⟨(LinearMap.snd _ _ _).comp z.val,by
      intro m x hx
      have h : (z.val x).2 ∈ V.part (m+(n+1)-1) := (z.property m x hx).2
      rwa [show m+(n+1)-1=m+n by omega] at h⟩,
    ⟨-((LinearMap.fst _ _ _).comp z.val),by
      intro m x hx
      exact Submodule.neg_mem _ (z.property m x hx).1⟩)
  map_add' x y := by
    apply Prod.ext
    · rfl
    · exact Subtype.ext (LinearMap.ext fun t => neg_add (x.val t).1 (y.val t).1)
  map_smul' c z := by
    apply Prod.ext
    · rfl
    · exact Subtype.ext (LinearMap.ext fun t => (smul_neg c (z.val t).1).symm)

theorem swapRows_bij (n : ℤ) : Function.Bijective (swapRows V a U n) := by
  constructor
  · intro z w h
    have h1 := congrArg Prod.snd h
    have h2 := congrArg Prod.fst h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact Prod.ext
      (neg_injective (DFunLike.congr_fun (congrArg Subtype.val h1) x))
      (DFunLike.congr_fun (congrArg Subtype.val h2) x)
  · rintro ⟨x,y⟩
    have h : (-y.val).prod x.val ∈ homPart U.obj (addAxis V a) (n+1) := by
      intro m z hz
      refine ⟨Submodule.neg_mem _ (y.property _ _ hz),?_⟩
      change x.val z ∈ V.part (m+(n+1)-1)
      rw [show m+(n+1)-1=m+n by omega]
      exact x.property _ _ hz
    exact ⟨⟨_,h⟩,Prod.ext rfl (Subtype.ext (LinearMap.ext fun t => neg_neg (y.val t)))⟩

theorem swapRows_d (n : ℤ) (z : (hom U.obj (addAxis V a)).X (n+1)) :
    (DiagonalTower.cone (hom U.obj V) a).d n (swapRows V a U n z) =
      swapRows V a U (n+1) (- (hom U.obj (addAxis V a)).d (n+1) z) := by
  apply Prod.ext
  · apply Subtype.ext
    apply LinearMap.ext
    intro x
    change ((hom U.obj V).d n (swapRows V a U n z).1).val x + a • -(z.val x).1 =
      -(((hom U.obj (addAxis V a)).d (n+1) z).val x).2
    rw [hom_apply,hom_apply,twist_succ]
    change V.D (z.val x).2 - twist n (z.val (U.obj.D x)).2 + a • -(z.val x).1 =
      -(algebraMap A (Periodic A) a • (z.val x).1 - V.D (z.val x).2 -
        (-twist n (z.val (U.obj.D x))).2)
    rw [IsScalarTower.algebraMap_smul,smul_neg]
    unfold twist
    split <;> (try simp only [Prod.snd_neg]) <;> abel
  · apply Subtype.ext
    apply LinearMap.ext
    intro x
    change -(((hom U.obj V).d (n+1) (swapRows V a U n z).2).val x) =
      -(-(((hom U.obj (addAxis V a)).d (n+1) z).val x).1)
    rw [hom_apply,hom_apply]
    change -(V.D (-(z.val x).1) - twist (n+1) (-(z.val (U.obj.D x)).1)) =
      -(-(V.D (z.val x).1 - (twist (n+1) (z.val (U.obj.D x))).1))
    rw [map_neg]
    unfold twist
    split <;> (try simp only [Prod.fst_neg]) <;> abel

def single : Natural (suspend (rep (addAxis V a))) (K (rep V) a) where
  atObj T := { app := swapRows V a T, comm := swapRows_d V a T }
  natural _ _ _ _ _ _ := rfl

theorem single_iso : (single V a).Iso := fun T n => swapRows_bij V a T n

#print axioms swapRows_d
#print axioms single_iso
end
end HigherReconstruction.DiagonalDualProbe
