import HigherReconstruction.DiagonalSelectedCornerUnary
import HigherReconstruction.KGArrow
import HigherReconstruction.KTRoof
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open DiagonalTower DiagonalClasses DiagonalDGA PointRecovery.Morita
open Characteristic.K Characteristic.K.HExt FormalDiagonalHessian DiagonalMixed
open BarTriangular BarVariation BarCoderivation HHPrimitive
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
variable {k : Type} [Field k] {D E F G : Cochain k}

theorem chainHom_comp (f : Chain D E) (g : Chain E F) (n : ℤ) :
    onH (g.comp f) n = (onH g n).comp (onH f n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (exacts D n).mkQ_surjective x
  rw [LinearMap.comp_apply,onH_cls,onH_cls,onH_cls]
  rfl

theorem quasi_of_unit_square (u : Chain D E) (v : Chain D F) (c : Chain F G)
    (f : Chain E G) (hu : Quasi u) (hv : Quasi v) (hc : Quasi c)
    (sq : f.comp u = c.comp v) : Quasi f := by
  apply PointRecovery.Morita.Table.quasi_of_bij
  intro n
  have h : (onH f n).comp (onH u n) = (onH c n).comp (onH v n) := by
    rw [← chainHom_comp,← chainHom_comp,sq]
  have bij : Function.Bijective ((onH f n).comp (onH u n)) := by
    rw [h]
    exact (onH_bij c hc n).comp (onH_bij v hv n)
  constructor
  · intro x y e
    obtain ⟨a,rfl⟩ := (onH_bij u hu n).surjective x
    obtain ⟨b,rfl⟩ := (onH_bij u hu n).surjective y
    exact congrArg (onH u n) (bij.injective e)
  · intro y
    obtain ⟨x,hx⟩ := bij.surjective y
    exact ⟨onH u n x,hx⟩

section
variable {O A I : Type} [Fintype I] [DecidableEq I] {J : ℤ → Type}
  [∀ n, Fintype (J n)] {H : Incidence A O} {x : O}
  (P : AnchoredArrow k A (Sigma J) H x) (g : A → ℤ)
  (V : P.Valid g (susp J)) (S : SideData k I false J) (hs : S.FullValid P.source)
  (M : PointRecovery.Morita.Category.{0,0,1} k) (e : M.Obj)

/-- Two named degreewise comparisons supplied by the strict-unital
enveloping construction. Its left adjunction induces exactly these dg
arrows when read on the two chosen unary Taylor maps; neither arrow is
assumed quasi-fully faithful. For the right leg, the target is the actual
End of the image of the object x in the common twisted perfect hull.
The Marked Yoneda unit into that corner is the COS unit followed by the
fully faithful representable embedding, not an arbitrary extra map. -/
structure RectifiedOne where
  Q : DiagonalDGA.Algebra k
  u : Chain (zeroCode k (susp J)) Q.c
  v : Chain (zeroCode k (g ∘ (Subtype.val : HomLabel H x x → A))) (M.dg.hom e e)
  u_quasi : Quasi u
  v_quasi : Quasi v
  koszul : Morphism (RingHom.id k) Q (HExt.model S.b false)
  marked : Morphism (RingHom.id k) Q (M.dg.atLabel e)
  koszul_unit : koszul.f.comp u = fullFirst S hs V.minimal
  marked_unit : marked.f.comp u = v.comp (cornerFirst P g V)

namespace RectifiedOne
variable (R : RectifiedOne P g V S hs M e)

theorem koszul_quasi : Quasi R.koszul.f := by
  apply quasi_of_unit_square R.u (fullFirst S hs V.minimal) (Chain.id _) _ R.u_quasi
    (fullFirst_quasi S hs V.minimal)
  · constructor
    · intro n y hy
      exact ⟨y,hy,0,by simp [Chain.id]⟩
    · rintro n y _ ⟨w,hw⟩
      exact ⟨w,hw⟩
  · exact R.koszul_unit

theorem marked_quasi (cm : Minimal (g ∘ (Subtype.val : HomLabel H x x → A)) P.target) : Quasi R.marked.f :=
  quasi_of_unit_square R.u (cornerFirst P g V) R.v _ R.u_quasi
    (cornerFirst_quasi P g V cm) R.v_quasi R.marked_unit

def path (cm : Minimal (g ∘ (Subtype.val : HomLabel H x x → A)) P.target) : COS.Zigzag (Assemble.dg (HExt.model S.b false)) (Assemble.dg (M.dg.atLabel e)) := by
  let f := (Assemble.ofIndexed R.koszul).edge (Assemble.indexed_test R.koszul R.koszul_quasi)
  let h := (Assemble.ofIndexed R.marked).edge (Assemble.indexed_test R.marked (marked_quasi P g V S hs M e R cm))
  exact .fwd (.bwd (.nil _) f) h

#print axioms koszul_quasi
#print axioms marked_quasi
#print axioms path
end RectifiedOne
end
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
