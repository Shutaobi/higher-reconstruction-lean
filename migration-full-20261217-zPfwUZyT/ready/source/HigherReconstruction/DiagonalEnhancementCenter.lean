import HigherReconstruction.DiagonalEnhancementRestrict
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


/-- Ordinary center of H⁰ of the enhanced category. An HH⁰ class acts
by such a center element, but we do not assume the converse. -/
structure Center (L : Table.{u,v,w} k S) where
  val : ∀ i, L.Hom i i 0
  natural : ∀ {x y : S} (f : L.Hom x y 0),
    L.comp (zero_add 0) (val y) f = L.comp (zero_add 0) f (val x)

namespace Center
variable (c : L.Center)

@[ext] theorem ext {c d : L.Center} (h : ∀ i, c.val i = d.val i) : c=d := by
  cases c
  cases d
  have e := funext h
  simp only at e
  cases e
  rfl

theorem conjugate (m : L.Match U V) :
    c.val V = L.comp (zero_add 0)
      (L.comp (zero_add 0) (degreeZero m.f) (c.val U)) (degreeZero m.g) := by
  rw [← c.natural,L.reassocH (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
    m.fg,(unitH _).2]

theorem vanishes (m : L.Match U V) (h : c.val U = 0) : c.val V=0 := by
  rw [c.conjugate m,h,← postH,← preH,map_zero,map_zero]

end Center

namespace Embedding
variable (F : L.Embedding M)

def mapH (U V : S) : L.Hom U V 0 ≃ₗ[k] M.Hom (F.obj U) (F.obj V) 0 :=
  LinearEquiv.ofBijective (onH (F.arrow.f U V) 0) (onH_bij _ (F.arrow.quasi U V) 0)

theorem mapH_mul (f : L.Hom V W 0) (g : L.Hom U V 0) :
    F.mapH U W (L.comp (zero_add 0) f g) =
      M.comp (zero_add 0) (F.mapH V W f) (F.mapH U V g) :=
  F.arrow.composition (zero_add 0) f g

def restrictCenter (z : M.Center) : L.Center where
  val i := (F.mapH i i).symm (z.val (F.obj i))
  natural {x y} f := by
    apply (F.mapH x y).injective
    rw [mapH_mul,mapH_mul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,z.natural]

theorem on_image (z : M.Center) (i : S) :
    F.mapH i i ((F.restrictCenter z).val i) = z.val (F.obj i) :=
  (F.mapH i i).apply_symm_apply _

#print axioms Center.vanishes
#print axioms restrictCenter
end Embedding
end Table
end HigherReconstruction.PointRecovery.Morita
end
