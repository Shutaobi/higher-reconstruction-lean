import HigherReconstruction.DiagonalGroundAlgebra
import HigherReconstruction.DiagonalInjectiveCriterion
import HigherReconstruction.DiagonalKunnethProjection

/-! # Acyclic complexes of vector spaces are right-linearly contractible over k -/
namespace HigherReconstruction.DiagonalDGA.Ground
noncomputable section
open DiagonalWeights DiagonalTower DiagonalRight DiagonalTensor DiagonalEnriched
universe u v
variable {k : Type u} [Field k] {n q t : ℤ}

variable (C : Cochain.{u,v} k)

def primitive (n : ℤ) : C.X (n+1) →ₗ[k] C.X n :=
  (liftD C n).comp (LinearMap.id - (liftD C (n+1)).comp (C.d (n+1)))

theorem primitive_eq (n : ℤ) (x : C.X (n+1)) :
    primitive C n x = liftD C n (x - liftD C (n+1) (C.d (n+1) x)) := rfl

theorem contract (h : Acyclic C) (n : ℤ) (x : C.X (n+1)) :
    C.d n (primitive C n x) + primitive C (n+1) (C.d (n+1) x) = x := by
  have hc : ∀ y : C.X (n+1), C.d (n+1) y = 0 → C.d n (liftD C n y) = y := by
    intro y hy
    obtain ⟨z,rfl⟩ := h n y hy
    exact d_liftD C n z
  rw [primitive_eq,primitive_eq,C.dd,map_zero,sub_zero,hc _ (by rw [map_sub,d_liftD,sub_self]),
    sub_add_cancel]

variable (M : ModuleR (fieldDGA.{u,v} k).source)

def homotopy : (maps M M).X (-1) :=
  ⟨fun X q t e => by
    have h := e.down
    obtain rfl : t+1=q := by omega
    exact primitive (M.c X) t,by
      intro X Y q r s t m a b c e g x
      cases X
      cases Y
      by_cases h : r=0
      · subst r
        obtain rfl : q=s := by omega
        obtain rfl : t=m := by omega
        obtain ⟨a,rfl⟩ := of_zero k g
        have hm (m : ℤ) (y : (M.c ()).X m) :
            M.act (X:=()) (Y:=()) m 0 m (add_zero _) (fieldDGA.{u,v} k).u y = y :=
          M.unital () m y
        rw [map_smul,LinearMap.smul_apply,hm,map_smul,map_smul,LinearMap.smul_apply,hm]
      · rw [of_degree k g h,map_zero,LinearMap.zero_apply,map_zero,map_zero,LinearMap.zero_apply]⟩

theorem homotopy_eq (n : ℤ) (x : (M.c ()).X (n+1)) :
    (homotopy M).val () (n+1) n ⟨by omega⟩ x = primitive (M.c ()) n x := rfl

theorem contraction (h : Acyclic (M.c ())) : (maps M M).d (-1) (homotopy M) = one M := by
  apply graded_ext
  intro X q t e x
  cases X
  obtain ⟨a,rfl⟩ : ∃ a : ℤ,q=a+1 := ⟨q-1,by omega⟩
  obtain ⟨rfl⟩ : a+1=t := by omega
  rw [maps_d (homotopy M) () (show -1+(a+1)=a by omega),homotopy_eq,homotopy_eq,
    twist,if_neg (by decide : ¬(-1:ℤ)%2=0),sub_neg_eq_add,contract _ h]
  rfl

theorem injective : KInjective M := by
  apply RightOrthogonal.injective
  apply RightOrthogonal.from_contraction
  intro P h
  exact (boundary_at (n:=-1) (one P)).mpr ⟨homotopy P,contraction P (h ())⟩

#print axioms contraction
#print axioms injective
end
end HigherReconstruction.DiagonalDGA.Ground
