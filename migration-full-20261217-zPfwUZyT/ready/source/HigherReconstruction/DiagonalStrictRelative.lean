import HigherReconstruction.DiagonalStrictInduced

/-! # Degreewise injective quasi-isomorphism implies acyclicity of its quotient -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Frame
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA StrictDG
universe u v
variable {k : Type u} {A B : Type v} [Field k] {g : A → ℤ} {h : B → ℤ}
    {D : RawDG k g} {E : RawDG k h} {p q : ℤ}
    {U V : DiagonalDGA.Algebra.{u,max u v} k}
    (F : Frame D U) (G : Frame E V) (α : Morphism (RingHom.id k) U V)

theorem exact_modulo {C J : Cochain.{u,v} k} (a : Chain C J)
    (hi : ∀ n, Function.Injective (a.app n)) (hq : Quasi a)
    (x : J.X (p+1)) (y : C.X (p+1+1)) (e : a.app (p+1+1) y = J.d (p+1) x) :
    ∃ z w, a.app (p+1) z + J.d p w = x := by
  have dy : C.d (p+1+1) y = 0 := by
    apply hi
    rw [← a.comm,e,J.dd,map_zero]
  obtain ⟨t,ht⟩ := hq.detect (p+1) y dy ⟨x,e.symm⟩
  have dx : J.d (p+1) (x - a.app (p+1) t) = 0 := by
    rw [map_sub,a.comm,ht,e,sub_self]
  obtain ⟨b,_,w,hw⟩ := hq.lift p _ dx
  refine ⟨b+t,w,?_⟩
  rw [map_add,add_right_comm,hw,sub_add_cancel]

theorem strict_exact (hi : ∀ n, Function.Injective (α.f.app n)) (hq : Quasi α.f) :
    (F.strict G α).RelativeExact := by
  rintro p x hx ⟨y,hy⟩
  have gy := (F.strict G α).reflect_grade (F.strict_injective G α hi)
    (hy.symm ▸ graded_d E hx : Grade h (p+1) ((F.strict G α).f y))
  obtain ⟨x',rfl⟩ := G.get hx
  obtain ⟨y',rfl⟩ := F.get gy
  rw [F.strict_encode,← G.d] at hy
  have hq' : Quasi (chainOf α) := ⟨hq.lift,hq.detect⟩
  obtain ⟨z,w,e⟩ := exact_modulo (chainOf α) hi hq' x' y' (G.injective _ hy)
  apply Submodule.mem_sup.mpr
  refine ⟨_,⟨F.encode (p+1) z,rfl⟩,_,⟨G.encode p w,rfl⟩,?_⟩
  rw [F.strict_encode,← G.d,← map_add,e]

def contraction (hi : ∀ n, Function.Injective (α.f.app n)) (hq : Quasi α.f) :
    BarArrow.Contraction (F.strict G α).arrow :=
  (F.strict G α).contract (F.strict_injective G α hi) (F.strict_exact G α hi hq)

#print axioms exact_modulo
#print axioms strict_exact
#print axioms contraction
end HigherReconstruction.Characteristic.DiagonalBar.Frame
end
