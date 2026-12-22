import HigherReconstruction.DiagonalEnhancementHom

/-! Explicit transport of actual native cohomology in the degree;
no new identifications or equivalences of different cochain objects. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTower
open DiagonalClasses (H onH)
universe u v w
variable {k : Type u} [Field k] {D E : Cochain.{u,v} k}
  {S : Type w} {L : Table.{u,v,w} k S} {A B C : S}

theorem actualNativeGradeCast_injective31 {F : ℤ → Type v} {i j : ℤ} (e : i=j) :
    Function.Injective (cast (congrArg F e)) := by
  subst j
  intro a b h
  exact h

theorem actualNativeGradeCast_back31 {F : ℤ → Type v} {i j : ℤ} (e : i=j) (a : F j) :
    cast (congrArg F e) (cast (congrArg F e.symm) a) = a := by
  subst j
  rfl

theorem actualNativeOnH_castGrade31 (f : Chain D E) {i j : ℤ} (e : i=j) (x : H D i) :
    cast (congrArg (H E) e) (onH f i x) =
      onH f j (cast (congrArg (H D) e) x) := by
  subst j
  rfl

theorem actualNativeComp_castCod31 {i j p q : ℤ} (e : p=q) (r : i+j=p)
    (x : L.Hom B C i) (y : L.Hom A B j) :
    cast (congrArg (L.Hom A C) e) (L.comp r x y) = L.comp (r.trans e) x y := by
  subst q
  rfl

#print axioms actualNativeGradeCast_injective31
#print axioms actualNativeGradeCast_back31
#print axioms actualNativeOnH_castGrade31
#print axioms actualNativeComp_castCod31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
