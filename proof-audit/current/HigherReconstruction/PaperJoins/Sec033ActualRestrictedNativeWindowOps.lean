import HigherReconstruction.HRFormsMCModel

/-! The same genuine polynomial-form construction restricted to actual
subspaces in each finite window. All closure fields are elementary
linear statements about the given actual finite operations. The
restricted Ops and its all-dimensional locus are constructed here,
rather than supplied as a DR-model or component oracle. -/
noncomputable section
namespace HigherReconstruction.HRForms
variable {k : Type} [Field k]
set_option maxHeartbeats 1000000
structure RelativeWindowOps33 (A : Ops k) where
  space : ∀ p m, Submodule k ((A.D p).G m)
  lower : ∀ p {i j} (h : i≤j) {x}, x∈space p j → (A.D p).down i j h x∈space p i
  d_mem : ∀ p m {x}, x∈space (p+1) m → A.δ p m x∈space (p+1+1) m
  b_mem : ∀ p q m {x y}, x∈space (p+1) m → y∈space (q+1) m →
    A.B p q m x y∈space ((p+1)+(q+1)) m

namespace RelativeWindowOps33
variable {A : Ops k} (S : RelativeWindowOps33 A)

def tower (p : ℤ) : Tower k where
  G m := S.space p m
  down i j h := (((A.D p).down i j h).comp (S.space p j).subtype).codRestrict
    (S.space p i) (fun x=>S.lower p h x.property)

def diff (p : ℤ) (m : ℕ) : S.space (p+1) m →ₗ[k] S.space (p+1+1) m :=
  ((A.δ p m).comp (S.space (p+1) m).subtype).codRestrict (S.space (p+1+1) m)
    (fun x=>S.d_mem p m x.property)

def binaryFirst (p q : ℤ) (m : ℕ) (x : S.space (p+1) m) :
    S.space (q+1) m →ₗ[k] S.space ((p+1)+(q+1)) m :=
  ((A.B p q m x.val).comp (S.space (q+1) m).subtype).codRestrict (S.space ((p+1)+(q+1)) m)
    (fun y=>S.b_mem p q m x.property y.property)

def binary (p q : ℤ) (m : ℕ) :
    S.space (p+1) m →ₗ[k] S.space (q+1) m →ₗ[k] S.space ((p+1)+(q+1)) m where
  toFun x := S.binaryFirst p q m x
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change A.B p q m (x.val+y.val) z.val=A.B p q m x.val z.val+A.B p q m y.val z.val
    rw [map_add,LinearMap.add_apply]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change A.B p q m (c • x.val) y.val=c • A.B p q m x.val y.val
    rw [map_smul,LinearMap.smul_apply]

def ops : Ops k where
  D := S.tower
  δ := S.diff
  lowerD p _i _j h x := Subtype.ext (A.lowerD p h x.val)
  square p m x := Subtype.ext (A.square p m x.val)
  B := S.binary
  lowerB p q _i _j h x y := Subtype.ext (A.lowerB p q h x.val y.val)

end RelativeWindowOps33

#print axioms RelativeWindowOps33.ops
end HigherReconstruction.HRForms
