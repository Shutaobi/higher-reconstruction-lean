import HigherReconstruction.DiagonalWalkRawDiff31

/-! The actual uncurved suspended multiplication cochain of the native
dg Table: b1(sa)=-s(da), b2(sa,sb)=(-1)^(|a|-1)s(ab), all other
arities zero. This is the same suspension used by the old signed bar. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d : S} {p q j n : ℤ}
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 150000

def nativeStructureOneValue31 (a : (L.hom x y).X p) (e : p+1=n) : (L.hom x y).X n :=
  rawDiffTransportLM31 (L.hom x y) e (-(L.hom x y).d p a)

def nativeStructureTwoValue31 (a : (L.hom y z).X p) (b : (L.hom x y).X q)
    (e : p+q=n) : (L.hom x z).X n :=
  rawDiffTransportLM31 (L.hom x z) e (twist (p-1) (L.m rfl a b))

def nativeStructure31 (L : Table.{u,v,w} k S) : TermsAt L (1+1) :=
  fun {x y n} w => by
    cases w with
    | nil => exact fun _ => 0
    | @cons y z p a u =>
      cases u with
      | nil =>
          exact fun h => nativeStructureOneValue31 (L:=L) a
            (show p+1=n by rw [deg_cons,deg_nil] at h; omega)
      | @cons t y q b u =>
          cases u with
          | nil =>
              exact fun h => nativeStructureTwoValue31 (L:=L) a b
                (show p+q=n by rw [deg_cons,deg_cons,deg_nil] at h; omega)
          | cons c u => exact fun _ => 0

theorem nativeStructure31_nil (h : (nil (L:=L) x).deg+(1+1)=n) :
    nativeStructure31 L (.nil x) h = 0 := rfl

theorem nativeStructure31_one (a : (L.hom x y).X p)
    (h : (cons a (.nil x)).deg+(1+1)=n) (e : p+1=n) :
    nativeStructure31 L (.cons a (.nil x)) h =
      rawDiffTransportLM31 (L.hom x y) e (-(L.hom x y).d p a) := rfl

theorem nativeStructure31_two (a : (L.hom y z).X p) (b : (L.hom x y).X q)
    (h : (cons a (.cons b (.nil x))).deg+(1+1)=n) (e : p+q=n) :
    nativeStructure31 L (.cons a (.cons b (.nil x))) h =
      rawDiffTransportLM31 (L.hom x z) e (twist (p-1) (L.m rfl a b)) := rfl

theorem nativeStructure31_higher (a : (L.hom d z).X p) (b : (L.hom y d).X q)
    (c : (L.hom x y).X j) {a₀ : S} (w : Walk L a₀ x)
    (h : (cons a (.cons b (.cons c w))).deg+(1+1)=n) :
    nativeStructure31 L (.cons a (.cons b (.cons c w))) h = 0 := rfl

#print axioms nativeStructure31_nil
#print axioms nativeStructure31_one
#print axioms nativeStructure31_two
#print axioms nativeStructure31_higher
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
