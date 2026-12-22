import HigherReconstruction.DiagonalSplitCokernel

/-! # The transported module structure on the cokernel coordinates -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}
namespace Injection
variable (s : Injection M)

variable {X Z : Q.Obj}

def act (n q t : ℤ) (e : n+q=t) :
    (Q.arrows X Z).X q →ₗ[Λ] s.K Z n →ₗ[Λ] s.K X t where
  toFun g := (s.proj X t).comp ((s.J.act n q t e g).comp (s.K Z n).subtype)
  map_add' g f := by
    apply LinearMap.ext
    intro x
    change s.proj X t (s.J.act n q t e (g+f) x.val) = _
    rw [map_add,LinearMap.add_apply,map_add]
    rfl
  map_smul' c g := by
    apply LinearMap.ext
    intro x
    change s.proj X t (s.J.act n q t e (c • g) x.val) = _
    rw [map_smul,LinearMap.smul_apply,map_smul]
    rfl

theorem act_proj (e : n+q=t) (g : (Q.arrows X Z).X q) (x : (s.J.c Z).X n) :
    s.act n q t e g (s.proj Z n x) = s.proj X t (s.J.act n q t e g x) := by
  change s.proj X t (s.J.act n q t e g (s.proj Z n x).val) = _
  rw [proj_eq,map_sub,← s.i.natural,map_sub,s.proj_i,sub_zero]

theorem proj_onto (X : Q.Obj) (n : ℤ) : Function.Surjective (s.proj X n) :=
  fun x => ⟨x.val,s.proj_val X n x⟩

def coker : ModuleR Q where
  c := s.cokerC
  act := s.act
  unital X n x := by
    obtain ⟨z,rfl⟩ := s.proj_onto X n x
    exact (s.act_proj (add_zero n) (Q.unit X) z).trans (congrArg (s.proj X n) (s.J.unital X n z))
  assoc {X Z T} n q r x g f := by
    obtain ⟨z,rfl⟩ := s.proj_onto T n x
    change s.act (n+q) r (n+q+r) rfl f (s.act n q (n+q) rfl g (s.proj T n z)) =
      s.act n (q+r) (n+q+r) (add_assoc n q r).symm (Q.mul q r g f) (s.proj T n z)
    rw [act_proj,act_proj,act_proj,s.J.assoc]
  leibniz {X Z} n q x f := by
    obtain ⟨z,rfl⟩ := s.proj_onto Z n x
    change s.d X (n+q) (s.act n q (n+q) rfl f (s.proj Z n z)) =
      s.act (n+1) q (n+q+1) (by omega) f (s.d Z n (s.proj Z n z)) +
      twist n (s.act n (q+1) (n+q+1) (by omega) ((Q.arrows X Z).d q f) (s.proj Z n z))
    rw [act_proj,d_proj,d_proj,act_proj,act_proj,s.J.leibniz,map_add,twist_map]

def quotient : Natural s.J s.coker where
  atObj X := {app := s.proj X,comm := s.d_proj X}
  natural _ _ _ e g x := (s.act_proj e g x).symm

#print axioms coker
#print axioms quotient
end Injection
end
end HigherReconstruction.DiagonalEnriched
