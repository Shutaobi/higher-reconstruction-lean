import HigherReconstruction.DiagonalBRTVNativeSizedRightYonedaRow31
import HigherReconstruction.DiagonalBRTVNativeSizedRightAllTable31

/-! Literal native singleton embedding into the actual right dg module
category; the component is a bijection in every homogeneous degree. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
open DiagonalRight DiagonalTower DiagonalWeights DiagonalNativeSizedRight31 DiagonalTriangle Table
universe u
variable {k : Type u} [Field k] {O : Type (u+1)} {p q n : ℤ}
variable (L : Table.{u,u+1,u+1} k O) (a : O)

theorem sizedRight_preservesOne31 :
    (sizedRightRow31 L a (singletonRightRep31 L a)).app 0 (L.id a) = one (singletonRightRep31 L a) := by
  apply graded_ext
  intro i q t e f
  obtain ⟨rfl⟩ : q=t := by omega
  exact (L.unit f).1

theorem sizedRight_preservesComp31 {a b c : O} (e : p+q=n)
    (x : (L.hom b c).X p) (y : (L.hom a b).X q) :
    (sizedRightRow31 L a (singletonRightRep31 L c)).app n (L.m e x y) =
      times e ((sizedRightRow31 L b (singletonRightRep31 L c)).app p x) ((sizedRightRow31 L a (singletonRightRep31 L b)).app q y) := by
  apply graded_ext
  intro i r t h f
  exact L.assoc e h x y f

def sizedRightSingletonYoneda31 : L.Embedding (sizedRightCategory31 (singletonRightSource31 L)).dg where
  obj := singletonRightRep31 L
  arrow := {
    f i j := sizedRightRow31 L i (singletonRightRep31 L j)
    one i := sizedRight_preservesOne31 L i
    mul e x y := sizedRight_preservesComp31 L e x y
    quasi i j := DiagonalTriangle.bij_quasi _ _ (sizedRightRow_bij31 L i (singletonRightRep31 L j)) }

theorem sizedRightSingletonYoneda_bij31 (i j : O) (n : ℤ) :
    Function.Bijective (((sizedRightSingletonYoneda31 L).arrow.f i j).app n) := sizedRightRow_bij31 L i (singletonRightRep31 L j) n

#print axioms sizedRight_preservesOne31
#print axioms sizedRight_preservesComp31
#print axioms sizedRightSingletonYoneda31
#print axioms sizedRightSingletonYoneda_bij31
end HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
end
