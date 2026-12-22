import HigherReconstruction.DiagonalAcyclic

/-! The literal degreewise kernel of the same raw chain map. Equal
composites of two lifts give their actual pointwise difference here;
the already given Cover fills kernel cycles in this very subcomplex. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower
open DiagonalEnriched (Acyclic)

universe u v
variable {R : Type u} [CommRing R] {A B P : Cochain.{u,v} R}

def nativeRawChainKernel31 (p : Chain A B) : Cochain.{u,v} R where
  X n := LinearMap.ker (p.app n)
  group _ := inferInstance
  module _ := inferInstance
  d n := ((A.d n).comp (LinearMap.ker (p.app n)).subtype).codRestrict
    (LinearMap.ker (p.app (n + 1))) (by
      intro x
      apply LinearMap.mem_ker.mpr
      change p.app (n + 1) (A.d n x.val) = 0
      rw [← p.comm n x.val, LinearMap.mem_ker.mp x.property, map_zero])
  dd n x := by
    apply Subtype.ext
    exact A.dd n x.val

theorem nativeRawChainKernel_acyclic31 (p : Chain A B) (hp : Cover p) :
    Acyclic (nativeRawChainKernel31 p) := by
  intro n x hx
  have hclosed : A.d (n + 1) x.val = 0 :=
    congrArg (fun a : LinearMap.ker (p.app (n + 1 + 1)) => a.val) hx
  have hker : p.app (n + 1) x.val = 0 := LinearMap.mem_ker.mp x.property
  obtain ⟨y,hy,hyker⟩ := hp.acyclic n x.val hclosed hker
  exact ⟨⟨y,LinearMap.mem_ker.mpr hyker⟩,Subtype.ext hy⟩

def nativeRawDifferenceInChainKernel31 (p : Chain A B) (f g : Chain P A)
    (hp : Chain.comp p f = Chain.comp p g) : Chain P (nativeRawChainKernel31 p) where
  app n := (f.app n - g.app n).codRestrict (LinearMap.ker (p.app n)) (by
    intro x
    apply LinearMap.mem_ker.mpr
    change p.app n (f.app n x - g.app n x) = 0
    have hAt : p.app n (f.app n x) = p.app n (g.app n x) :=
      congrArg (fun e : Chain P B => e.app n x) hp
    rw [map_sub,hAt,sub_self])
  comm n x := by
    apply Subtype.ext
    change A.d n (f.app n x - g.app n x) =
      f.app (n + 1) (P.d n x) - g.app (n + 1) (P.d n x)
    rw [map_sub,f.comm,g.comm]

theorem nativeRawDifferenceInChainKernel_read31 (p : Chain A B) (f g : Chain P A)
    (hp : Chain.comp p f = Chain.comp p g) (n : ℤ) (x : P.X n) :
    ((nativeRawDifferenceInChainKernel31 p f g hp).app n x).val = f.app n x - g.app n x :=
  rfl

#print axioms nativeRawChainKernel_acyclic31
#print axioms nativeRawDifferenceInChainKernel_read31
end HigherReconstruction.DiagonalTower
end
