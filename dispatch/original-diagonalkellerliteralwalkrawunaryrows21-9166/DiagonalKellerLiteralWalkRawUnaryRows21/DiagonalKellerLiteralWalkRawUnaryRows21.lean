import HigherReconstruction.DiagonalKellerLiteralWalkRawFaceRoster21

/-! The unary part of the exact old scan roster, retaining the
first (inside) entry of every ordered inside/following pair. This
keeps every original unary position even if its value is zero. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower

private def rawKellerWalkUnaryRowsSelect21 {V : Type*} : List V → List V
  | a :: _ :: rest => a :: rawKellerWalkUnaryRowsSelect21 rest
  | _ => []

universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z c a : S} {p r n : ℤ}

def rawKellerWalkPrefixUnaryRows21 (f : TermsAt L r) (v : Walk L c z)
    (w : Walk L y c) (u : Walk L x y) (h : v.deg+w.deg+u.deg+r+1=n) :
    List ((L.hom x z).X n) :=
  rawKellerWalkUnaryRowsSelect21 (rawKellerWalkScanPrefixFaces21 f v w u h)

def rawKellerWalkUnaryRows21 (f : TermsAt L r) (v : Walk L c z) (u : Walk L x c)
    (h : v.deg+u.deg+r+1=n) : List ((L.hom x z).X n) :=
  rawKellerWalkUnaryRowsSelect21 (rawKellerWalkScanFaces21 f v u h)

theorem rawKellerWalkPrefixUnaryRows_cons21 (f : TermsAt L r) (v : Walk L c z)
    (a₀ : (L.hom a c).X p) (w : Walk L y a) (u : Walk L x y)
    (h : v.deg+(p-1+w.deg)+u.deg+r+1=n) :
    rawKellerWalkPrefixUnaryRows21 f v (Walk.cons a₀ w) u h =
      inside f v a₀ (w.append u) (by rw [Walk.deg_append]; omega) ::
        rawKellerWalkPrefixUnaryRows21 f (v.append (Walk.cons a₀ (.nil a))) w u
          (by simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil]; omega) :=
  rfl

theorem rawKellerWalkUnaryRows_cons21 (f : TermsAt L r) (v : Walk L c z)
    (a₀ : (L.hom a c).X p) (u : Walk L x a) (h : v.deg+(p-1+u.deg)+r+1=n) :
    rawKellerWalkUnaryRows21 f v (Walk.cons a₀ u) h =
      inside f v a₀ u h ::
        rawKellerWalkUnaryRows21 f (v.append (Walk.cons a₀ (.nil a))) u
          (by simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil]; omega) :=
  rfl

#print axioms rawKellerWalkPrefixUnaryRows_cons21
#print axioms rawKellerWalkUnaryRows_cons21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
