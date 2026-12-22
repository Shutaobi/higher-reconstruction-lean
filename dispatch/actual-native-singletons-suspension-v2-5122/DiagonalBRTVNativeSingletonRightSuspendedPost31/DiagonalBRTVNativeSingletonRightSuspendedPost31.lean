import HigherReconstruction.DiagonalBRTVNativeSingletonRightSuspension31
import HigherReconstruction.DiagonalBRTVNativeSizedRightLeibniz31

/-! Simultaneous signed suspension of a homogeneous endomorphism
of the exact native singleton. The raw morphism commutator
changes sign; the right action and coefficient are unchanged. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalWeights DiagonalNativeSizedRight31
universe u v
variable {k : Type u} [Field k] {S : Type v}
variable {L : Table.{u,v,v} k S} {Y : S}

abbrev singletonRightSuspended31 (L : Table.{u,v,v} k S) (Y : S) :=
  suspend (singletonRightRep31 L Y)

def singletonRightSuspendedPost31 {p : ℤ} (b : (L.hom Y Y).X p) :
    (maps (singletonRightSuspended31 L Y) (singletonRightSuspended31 L Y)).X p :=
  ⟨fun U q t e => L.m (a:=U) (b:=Y) (c:=Y) (show p+(q+1)=t+1 by have := e.down; omega) b,by
    intro U V q r s t m e e₁ e₂ e₃ g x
    let a : p+(q+1)=t+1 := by omega
    let b' : p+(s+1)=m+1 := by omega
    change L.m b' b (L.m (shifted e) x g) = L.m (shifted e₃) (L.m a b x) g
    exact (L.reassoc a (shifted e₃) (shifted e) b' b x g).symm⟩

theorem singletonRightSuspendedPost_d31 {p : ℤ} (b : (L.hom Y Y).X p) :
    (maps (singletonRightSuspended31 L Y) (singletonRightSuspended31 L Y)).d p
      (singletonRightSuspendedPost31 b) =
      -singletonRightSuspendedPost31 ((L.hom Y Y).d p b) := by
  apply graded_ext
  intro U q t e x
  obtain ⟨rfl⟩ : p+q+1=t := by omega
  rw [maps_d _ U (rfl : p+q=p+q)]
  change -(L.hom U Y).d (p+q+1) (L.m (show p+(q+1)=p+q+1 by omega) b x) -
      twist p (L.m (show p+(q+1+1)=p+q+1+1 by omega) b (-(L.hom U Y).d (q+1) x)) =
    -(L.m (show p+1+(q+1)=p+q+1+1 by omega) ((L.hom Y Y).d p b) x)
  rw [L.leibniz,map_neg]
  unfold twist
  split <;> abel

theorem singletonRightSuspendedPost_sub31 {p : ℤ} (x y : (L.hom Y Y).X p) :
    singletonRightSuspendedPost31 (x-y) =
      singletonRightSuspendedPost31 x - singletonRightSuspendedPost31 y := by
  apply graded_ext
  intro U q t e b
  let g : p+(q+1)=t+1 := by omega
  change L.m g (x-y) b = L.m g x b - L.m g y b
  exact LinearMap.congr_fun (map_sub (L.m g) x y) b

theorem singletonRightSuspendedPost_one31 :
    singletonRightSuspendedPost31 (L.id Y) = one (singletonRightSuspended31 L Y) := by
  apply graded_ext
  intro U q t e b
  obtain ⟨rfl⟩ : q=t := by omega
  exact (L.unit b).1

#print axioms singletonRightSuspendedPost31
#print axioms singletonRightSuspendedPost_d31
#print axioms singletonRightSuspendedPost_sub31
#print axioms singletonRightSuspendedPost_one31
end HigherReconstruction.PointRecovery.Morita.Table
end
