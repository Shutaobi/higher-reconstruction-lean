import HigherReconstruction.DiagonalBRTVTest
import HigherReconstruction.DiagonalEnhancementHom

/-! Right multiplication of every degree on the same actual Yoneda
mapping cone used in Test.check. The degree-one column has the
original shifted degree; the Test projection i,h is unchanged. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTriangle (mappingCone)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z U V W : S}

abbrev nativeTestCone21 (t : L.Test X Y Z) (A : S) := mappingCone (L.post A t.f)

def nativeTestConeRight21 (t : L.Test X Y Z) {p q n : ℤ} (e : p+q=n)
    (a : (nativeTestCone21 t V).X p) (g : (L.hom U V).X q) :
    (nativeTestCone21 t U).X n :=
  (L.m e a.1 g, L.m (show p+1+q=n+1 by omega) a.2 g)

theorem nativeTestConeRight_assoc21 (t : L.Test X Y Z) {p q r a b n : ℤ}
    (e : p+q=a) (d : a+r=n) (e' : q+r=b) (d' : p+b=n)
    (x : (nativeTestCone21 t W).X p) (f : (L.hom V W).X q)
    (g : (L.hom U V).X r) :
    nativeTestConeRight21 t d (nativeTestConeRight21 t e x f) g =
      nativeTestConeRight21 t d' x (L.m e' f g) := by
  apply Prod.ext
  · exact L.reassoc e d e' d' x.1 f g
  · exact L.reassoc (show p+1+q=a+1 by omega) (show a+1+r=n+1 by omega)
      e' (show p+1+b=n+1 by omega) x.2 f g

theorem nativeTestConeRight_check21 (t : L.Test X Y Z) {p q n : ℤ} (e : p+q=n)
    (x : (nativeTestCone21 t V).X p) (g : (L.hom U V).X q) :
    (t.check U).app n (nativeTestConeRight21 t e x g) =
      L.m e ((t.check V).app p x) g := by
  change L.m (zero_add n) t.i.val (L.m e x.1 g) +
      L.m (show (-1:ℤ)+(n+1)=n by omega) t.h
        (L.m (show p+1+q=n+1 by omega) x.2 g) =
    L.m e (L.m (zero_add p) t.i.val x.1 +
      L.m (show (-1:ℤ)+(p+1)=p by omega) t.h x.2) g
  rw [map_add, LinearMap.add_apply]
  exact congrArg₂ HAdd.hAdd
    (L.reassoc (zero_add p) e e (zero_add n) t.i.val x.1 g).symm
    (L.reassoc (show (-1:ℤ)+(p+1)=p by omega) e (show p+1+q=n+1 by omega)
      (show (-1:ℤ)+(n+1)=n by omega) t.h x.2 g).symm

#print axioms nativeTestConeRight21
#print axioms nativeTestConeRight_assoc21
#print axioms nativeTestConeRight_check21
end HigherReconstruction.PointRecovery.Morita.Table
end
