import HigherReconstruction.HHBarCharUpperEquiv

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

namespace Characteristic.Upper

/-! Pre- and post-composition by the given 0-cycle.
No abstract dg category or model structure is assumed. -/
theorem bd_op (e : i+j=n) (x : Ar V W i) (y : Ar U V j)
    (hx : x ∈ boundaries (H V W) i) (hy : (H U V).d j y=0) :
    op e x y ∈ boundaries (H U W) n := by
  obtain ⟨m,rfl⟩ : ∃ m, i=m+1 := ⟨i-1,by omega⟩
  obtain ⟨rfl⟩ : m+j+1=n := by omega
  obtain ⟨z,rfl⟩ := (boundary_at _).mp hx
  exact (boundary_at _).mpr ⟨op rfl z y, by rw [op_d,hy,map_zero,twist_zero,add_zero]⟩

theorem op_bd (e : i+j=n) (x : Ar V W i) (y : Ar U V j)
    (hx : (H V W).d i x=0) (hy : y ∈ boundaries (H U V) j) :
    op e x y ∈ boundaries (H U W) n := by
  obtain ⟨m,rfl⟩ : ∃ m, j=m+1 := ⟨j-1,by omega⟩
  obtain ⟨rfl⟩ : i+m+1=n := by omega
  obtain ⟨z,rfl⟩ := (boundary_at _).mp hy
  refine (boundary_at _).mpr ⟨twist i (op rfl x z),?_⟩
  rw [twist_map,op_d,hx,map_zero,LinearMap.zero_apply,zero_add]
  unfold twist
  split <;> first | rfl | rw [neg_neg]

variable {f : Ar U V 0} {g : Ar V U 0}
def post (W : Probe A p) (hf : (H U V).d 0 f=0) :
    Chain (H W U) (H W V) where
  app n := op (zero_add n) f
  comm n x := by
    rw [op_d,hf,map_zero,LinearMap.zero_apply,zero_add]
    rfl

def pre (W : Probe A p) (hf : (H U V).d 0 f=0) :
    Chain (H V W) (H U W) where
  app n := (op (add_zero n)).flip f
  comm n x := by
    rw [LinearMap.flip_apply,op_d,hf,map_zero,twist_zero,add_zero]
    rfl

theorem retract_quasi {C D : Cochain.{u,u} A} (a : Chain C D) (b : Chain D C)
    (l : ∀ n x, C.d n x=0 → b.app n (a.app n x)-x ∈ boundaries C n)
    (r : ∀ n x, D.d n x=0 → a.app n (b.app n x)-x ∈ boundaries D n) : Quasi a where
  lift n y hy := by
    obtain ⟨w,hw⟩ := (boundary_at _).mp (r _ _ hy)
    exact ⟨b.app _ y,by rw [b.comm,hy,map_zero],-w,by rw [map_neg,hw];abel⟩
  detect n x hx h := by
    have z := boundary_map b _ ((boundary_at _).mpr h)
    have e := (boundaries C _).sub_mem z (l _ _ hx)
    rw [sub_sub_cancel] at e
    exact (boundary_at _).mp e

theorem post_inv (W : Probe A p) (I : Inverse f g) (n : ℤ)
    (x : Ar W U n) (h : (H W U).d n x=0) :
    (post W I.dg).app n ((post W I.df).app n x) - x ∈ boundaries (H W U) n := by
  have a := bd_op (zero_add n) _ _ I.gf h
  rw [map_sub,LinearMap.sub_apply] at a
  exact a

theorem pre_inv (W : Probe A p) (I : Inverse f g) (n : ℤ)
    (x : Ar V W n) (h : (H V W).d n x=0) :
    (pre W I.dg).app n ((pre W I.df).app n x) - x ∈ boundaries (H V W) n := by
  have a := op_bd (add_zero n) _ _ h I.fg
  rw [map_sub] at a
  exact a

def Inverse.sym (I : Inverse f g) : Inverse g f := ⟨I.dg,I.df,I.fg,I.gf⟩

theorem post_quasi (W : Probe A p) (I : Inverse f g) : Quasi (post W I.df) :=
  retract_quasi _ (post W I.dg) (post_inv W I) (post_inv W I.sym)

theorem pre_quasi (W : Probe A p) (I : Inverse f g) : Quasi (pre W I.df) :=
  retract_quasi _ (pre W I.dg) (pre_inv W I) (pre_inv W I.sym)

#print axioms post_quasi
#print axioms pre_quasi


end Characteristic.Upper
end HigherReconstruction
