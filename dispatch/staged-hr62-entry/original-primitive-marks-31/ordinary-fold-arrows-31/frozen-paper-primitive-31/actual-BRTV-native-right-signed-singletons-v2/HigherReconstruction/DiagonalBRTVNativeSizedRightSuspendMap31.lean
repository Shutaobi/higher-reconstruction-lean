import HigherReconstruction.DiagonalBRTVNativeSizedRightLeibniz31
import HigherReconstruction.DiagonalRightClosure

/-! Simultaneously suspend arbitrary modules in the actual native-sized
right category. Its homogeneous map keeps the same coefficients,
and the commutator changes sign. This is the iteration step for
literal shifted representatives, not a full pretr-hull claim. -/
noncomputable section
namespace HigherReconstruction.DiagonalNativeSizedRight31
open DiagonalRight DiagonalWeights
universe u v
variable {k : Type u} [CommRing k] {Q : Source.{u,v,v} k}
variable {M N P : ModuleR Q}

def suspendMap31 {p : ℤ} (f : (maps M N).X p) :
    (maps (suspend M) (suspend N)).X p :=
  ⟨fun X q t e => f.val X (q+1) (t+1) ⟨by have := e.down; omega⟩,by
    intro X Y q r s t m a b c e g x
    exact f.property (shifted a) (show p+(q+1)=t+1 by omega) (show p+(s+1)=m+1 by omega)
      (shifted e) g x⟩

theorem suspendMap_d31 {p : ℤ} (f : (maps M N).X p) :
    (maps (suspend M) (suspend N)).d p (suspendMap31 f) = -suspendMap31 ((maps M N).d p f) := by
  apply graded_ext
  intro X q t e x
  obtain ⟨rfl⟩ : p+q+1=t := by omega
  rw [maps_d _ X (rfl : p+q=p+q)]
  change -(N.c X).d (p+q+1) (f.val X (q+1) (p+q+1) ⟨by omega⟩ x) -
    twist p (f.val X (q+1+1) (p+q+1+1) ⟨by omega⟩ (-(M.c X).d (q+1) x)) =
    -(((maps M N).d p f).val X (q+1) (p+q+1+1) ⟨by omega⟩ x)
  rw [maps_d f X (show p+(q+1)=p+q+1 by omega),map_neg]
  unfold twist
  split <;> abel

theorem suspendMap_times31 {p q n : ℤ} (e : p+q=n) (f : (maps N P).X p) (g : (maps M N).X q) :
    suspendMap31 (times e f g) = times e (suspendMap31 f) (suspendMap31 g) := by
  apply graded_ext
  intro X r t h x
  have a := times_at e f g X (shifted h) (show q+(r+1)=q+r+1 by omega) x
  have b := times_at e (suspendMap31 f) (suspendMap31 g) X h (rfl : q+r=q+r) x
  exact a.trans b.symm

theorem suspendMap_sub31 {p : ℤ} (f g : (maps M N).X p) :
    suspendMap31 (f-g) = suspendMap31 f - suspendMap31 g := by
  apply graded_ext
  intro X q t e x
  rfl

theorem suspendMap_one31 (M : ModuleR Q) :
    suspendMap31 (one M) = one (suspend M) := by
  apply graded_ext
  intro X q t e x
  obtain ⟨rfl⟩ : q=t := by omega
  rfl

#print axioms suspendMap31
#print axioms suspendMap_d31
#print axioms suspendMap_times31
#print axioms suspendMap_sub31
#print axioms suspendMap_one31
end HigherReconstruction.DiagonalNativeSizedRight31
end
