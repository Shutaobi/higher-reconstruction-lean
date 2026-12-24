import HigherReconstruction.HHBarUnfoldPeriod

/-! Exact reindexing over the fixed even Laurent period. In the odd
branch q's residue 0/1 remains in the *base* label; only q²=u is
unfolded. This does not assume the comparison preserves or commutes
with q, which is not implied by k[u±]-linearity. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular
variable {k A : Type*} [Field k]
set_option maxHeartbeats 850000

def residueCount33 : Bool → ℕ
  | false => 1
  | true => 2

abbrev RelativeBaseLabel33 (d : Bool) (A : Type*) := A × Fin (residueCount33 d)

def relativeBaseGrade33 (d : Bool) (g : A → ℤ) (a : RelativeBaseLabel33 d A) : ℤ :=
  g a.1 + step d * (a.2.val:ℤ)

def relativeFrameForward33 (d : Bool) : A × ℤ → RelativeBaseLabel33 d A × ℤ :=
  match d with
  | false => fun a => ((a.1,⟨0,by decide⟩),a.2)
  | true => fun a => ((a.1,⟨(a.2%2).toNat,by change (a.2%2).toNat<2; omega⟩),a.2/2)

def relativeFrameBackward33 (d : Bool) (a : RelativeBaseLabel33 d A × ℤ) : A × ℤ :=
  (a.1.1,(a.1.2.val:ℤ)+factor d*a.2)

def relativeFrameEquiv33 (d : Bool) : A × ℤ ≃ RelativeBaseLabel33 d A × ℤ where
  toFun := relativeFrameForward33 d
  invFun := relativeFrameBackward33 d
  left_inv := by
    rintro ⟨a,i⟩
    cases d
    · simp [relativeFrameForward33,relativeFrameBackward33,factor]
    · apply Prod.ext
      · rfl
      · change ((i%2).toNat:ℤ)+2*(i/2)=i
        omega
  right_inv := by
    rintro ⟨⟨a,e⟩,r⟩
    cases d
    · have he : e = (0:Fin 1) := by
        apply Fin.ext
        have hb : e.val < 1 := e.isLt
        change e.val=0
        omega
      subst e
      simp [relativeFrameForward33,relativeFrameBackward33,factor]
    · apply Prod.ext
      · apply Prod.ext
        · rfl
        · apply Fin.ext
          change (((e.val:ℤ)+2*r)%2).toNat=e.val
          have h : e.val < 2 := e.isLt
          omega
      · change ((e.val:ℤ)+2*r)/2=r
        have h : e.val < 2 := e.isLt
        omega

/-- Actual integer degree is unchanged by splitting off the q residue. -/
theorem relativeFrame_grade33 (d : Bool) (g : A → ℤ) (a : A×ℤ) :
    wt false (relativeBaseGrade33 d g) (relativeFrameEquiv33 d a) = wt d g a := by
  rcases a with ⟨a,i⟩
  cases d
  · simp [relativeFrameEquiv33,relativeFrameForward33,relativeBaseGrade33,wt,step]
  · change g a+1*((i%2).toNat:ℤ)+2*(i/2)=g a+1*i
    omega

/-- Multiplication by every central u^n, including inverse powers, is
the exact Laurent shift of the reindexed frame; q's parity is unchanged. -/
theorem relativeFrame_period33 (d : Bool) (a : A×ℤ) (n : ℤ) :
    relativeFrameEquiv33 d (a.1,a.2+factor d*n) =
      ((relativeFrameEquiv33 d a).1,(relativeFrameEquiv33 d a).2+n) := by
  rcases a with ⟨a,i⟩
  cases d
  · simp [relativeFrameEquiv33,relativeFrameForward33,factor]
  · apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Fin.ext
        change (((i+2*n)%2).toNat) = (i%2).toNat
        omega
    · change (i+2*n)/2=i/2+n
      omega

/-- The literal invertible PBW relabelling on finite coefficient vectors. -/
def relativeFrameLinear33 (d : Bool) :
    Letters k (A×ℤ) ≃ₗ[k] Letters k (RelativeBaseLabel33 d A × ℤ) where
  toLinearMap := Finsupp.lmapDomain k k (relativeFrameEquiv33 d)
  invFun := Finsupp.lmapDomain k k (relativeFrameEquiv33 d).symm
  left_inv x := by
    change (Finsupp.lmapDomain k k (relativeFrameEquiv33 d).symm)
      ((Finsupp.lmapDomain k k (relativeFrameEquiv33 d)) x) = x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single a r =>
      change Finsupp.mapDomain (relativeFrameEquiv33 d).symm
        (Finsupp.mapDomain (relativeFrameEquiv33 d) (Finsupp.single a r)) = _
      rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single,Equiv.symm_apply_apply]
  right_inv x := by
    change (Finsupp.lmapDomain k k (relativeFrameEquiv33 d))
      ((Finsupp.lmapDomain k k (relativeFrameEquiv33 d).symm) x) = x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | single a r =>
      change Finsupp.mapDomain (relativeFrameEquiv33 d)
        (Finsupp.mapDomain (relativeFrameEquiv33 d).symm (Finsupp.single a r)) = _
      rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single,Equiv.apply_symm_apply]

@[simp] theorem relativeFrameLinear_single33 (d : Bool) (a : A×ℤ) (r : k) :
    relativeFrameLinear33 d (Finsupp.single a r) =
      Finsupp.single (relativeFrameEquiv33 d a) r := Finsupp.mapDomain_single

theorem relativeFrameLinear_period33 (d : Bool) (x : Letters k (A×ℤ)) (n : ℤ) :
    relativeFrameLinear33 d (shift (factor d*n) x) =
      shift n (relativeFrameLinear33 d x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a r => rw [shift_single,relativeFrameLinear_single33,relativeFrameLinear_single33,
      shift_single,relativeFrame_period33]

#print axioms relativeFrameEquiv33
#print axioms relativeFrame_grade33
#print axioms relativeFrame_period33
#print axioms relativeFrameLinear_period33
end HigherReconstruction.Characteristic.Unfold
