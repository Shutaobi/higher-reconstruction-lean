import HigherReconstruction.DiagonalBRTVCWOmegaCupPrefixOrdinary31
import HigherReconstruction.DiagonalBRTVCWOmegaCupRawTransitions31

/-! All three ordinary actions on one literal unsigned CW cut:
source, middle, and target. These are equations on the actual
normalized tensor rows, needed to cancel the two occurrences of
the middle differential in the internal Leibniz identity. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt prepend)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M M' N N' P P' : Coh R} {p m t uₒ : ℕ}

theorem prefixRow_atStage31 (f : M.M →ₗ[R] N.M) (p n : ℕ) :
    prefixRow31 k (atStage k (M:=M) (N:=N) p f) n =
      atStage k (M:=M) (N:=N) (p+n) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (prepend k (M:=M) (N:=N) (p+n) (p+n)) ih

theorem omegaArityCast_natural31 (f : M.M →ₗ[R] N.M) {a b : ℕ} (e : a = b) :
    (arityCast31 k N e).comp (atStage k (M:=M) (N:=N) a f) =
      (atStage k (M:=M) (N:=N) b f).comp (arityCast31 k M e) := by
  cases e
  simp only [arityCast_refl31,LinearMap.id_comp,LinearMap.comp_id]

theorem unsignedCup_native_pre31 (a : M'.M →ₗ[R] M.M)
    (f : RowAt k M N p t) (g : RowAt k N P m uₒ) :
    unsignedCupRow31 k (f.comp (atStage k (M:=M') (N:=M) p a)) g =
      (unsignedCupRow31 k f g).comp (atStage k (M:=M') (N:=M) (p+m) a) := by
  simp only [unsignedCupRow31,prefixRow_comp31,prefixRow_atStage31,LinearMap.comp_assoc]

theorem unsignedCup_native_middle31 (a : N.M →ₗ[R] N'.M)
    (f : RowAt k M N p t) (g : RowAt k N' P m uₒ) :
    unsignedCupRow31 k ((atStage k (M:=N) (N:=N') t a).comp f) g =
      unsignedCupRow31 k f (g.comp (atStage k (M:=N) (N:=N') m a)) := by
  apply LinearMap.ext
  intro x
  simp only [unsignedCupRow31,prefixRow_comp31,prefixRow_atStage31,LinearMap.comp_apply]
  exact congrArg (fun z : stage k N' (m+t) => arityCast31 k P (Nat.add_comm uₒ t) (prefixRow31 k g t z))
    (LinearMap.congr_fun (omegaArityCast_natural31 k a (Nat.add_comm t m)) (prefixRow31 k f m x))

theorem unsignedCup_native_post31 (a : P.M →ₗ[R] P'.M)
    (f : RowAt k M N p t) (g : RowAt k N P m uₒ) :
    unsignedCupRow31 k f ((atStage k (M:=P) (N:=P') uₒ a).comp g) =
      (atStage k (M:=P) (N:=P') (t+uₒ) a).comp (unsignedCupRow31 k f g) := by
  apply LinearMap.ext
  intro x
  simp only [unsignedCupRow31,prefixRow_comp31,prefixRow_atStage31,LinearMap.comp_apply]
  exact LinearMap.congr_fun (omegaArityCast_natural31 k a (Nat.add_comm uₒ t))
    (prefixRow31 k g t (arityCast31 k N (Nat.add_comm t m) (prefixRow31 k f m x)))

#print axioms prefixRow_atStage31
#print axioms omegaArityCast_natural31
#print axioms unsignedCup_native_pre31
#print axioms unsignedCup_native_middle31
#print axioms unsignedCup_native_post31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
