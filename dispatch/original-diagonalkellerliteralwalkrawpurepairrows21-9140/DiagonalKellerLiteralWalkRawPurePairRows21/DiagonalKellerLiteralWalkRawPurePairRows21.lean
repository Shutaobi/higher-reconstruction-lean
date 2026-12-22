import HigherReconstruction.DiagonalKellerLiteralWalkRawFaceRoster21

/-! The pure adjacent collapse subroster of the old ordered scan.
Keep the second entry of every nonterminal (inside,following) pair
and drop the last following entry only: it is the seam at a cut or
the true exterior on a full suffix. The output degree and both graph
endpoints stay fixed, and equal or zero values are never deduplicated. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower

private def rawKellerWalkPurePairRowsSelect21 {V : Type*} : List V → List V
  | _ :: b :: rest => if rest.isEmpty then [] else b :: rawKellerWalkPurePairRowsSelect21 rest
  | _ => []

universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z a₀ a₁ a₂ : S} {p j r n : ℤ}

def rawKellerWalkPrefixPurePairRows21 (f : TermsAt L r) (v : Walk L a₂ z)
    (w : Walk L y a₂) (u : Walk L x y) (h : v.deg+w.deg+u.deg+r+1=n) :
    List ((L.hom x z).X n) :=
  rawKellerWalkPurePairRowsSelect21 (rawKellerWalkScanPrefixFaces21 f v w u h)

def rawKellerWalkPurePairRows21 (f : TermsAt L r) (v : Walk L a₂ z) (u : Walk L x a₂)
    (h : v.deg+u.deg+r+1=n) : List ((L.hom x z).X n) :=
  rawKellerWalkPurePairRowsSelect21 (rawKellerWalkScanFaces21 f v u h)

theorem rawKellerWalkPrefixPurePairRows_single21 (f : TermsAt L r)
    (v : Walk L a₂ z) (a : (L.hom y a₂).X p) (u : Walk L x y)
    (h : v.deg+(p-1+0)+u.deg+r+1=n) :
    rawKellerWalkPrefixPurePairRows21 f v (Walk.cons a (.nil y)) u h = [] :=
  rfl

theorem rawKellerWalkPurePairRows_single21 (f : TermsAt L r)
    (v : Walk L a₂ z) (a : (L.hom x a₂).X p) (h : v.deg+(p-1+0)+r+1=n) :
    rawKellerWalkPurePairRows21 f v (Walk.cons a (.nil x)) h = [] :=
  rfl

theorem rawKellerWalkPrefixPurePairRows_cons_cons21 (f : TermsAt L r)
    (v : Walk L a₂ z) (a : (L.hom a₁ a₂).X p) (b : (L.hom a₀ a₁).X j)
    (w : Walk L y a₀) (u : Walk L x y) (h : v.deg+(p-1+(j-1+w.deg))+u.deg+r+1=n) :
    rawKellerWalkPrefixPurePairRows21 f v (Walk.cons a (Walk.cons b w)) u h =
      collapse f v a b (w.append u) (by rw [Walk.deg_append]; omega) ::
        rawKellerWalkPrefixPurePairRows21 f (v.append (Walk.cons a (.nil a₁))) (Walk.cons b w) u
          (by simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil]; omega) :=
  rfl

theorem rawKellerWalkPurePairRows_cons_cons21 (f : TermsAt L r)
    (v : Walk L a₂ z) (a : (L.hom a₁ a₂).X p) (b : (L.hom a₀ a₁).X j)
    (u : Walk L x a₀) (h : v.deg+(p-1+(j-1+u.deg))+r+1=n) :
    rawKellerWalkPurePairRows21 f v (Walk.cons a (Walk.cons b u)) h =
      collapse f v a b u h ::
        rawKellerWalkPurePairRows21 f (v.append (Walk.cons a (.nil a₁))) (Walk.cons b u)
          (by simp only [Walk.deg_append,Walk.deg_cons,Walk.deg_nil]; omega) :=
  rfl

#print axioms rawKellerWalkPrefixPurePairRows_single21
#print axioms rawKellerWalkPurePairRows_single21
#print axioms rawKellerWalkPrefixPurePairRows_cons_cons21
#print axioms rawKellerWalkPurePairRows_cons_cons21
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
