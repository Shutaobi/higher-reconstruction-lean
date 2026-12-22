import HigherReconstruction.HRMarkedNativeCupCohomology
import HigherReconstruction.HHBarCharSpliceClosure
import HigherReconstruction.DiagonalSignedMono

/-!
# Associativity and the existing literal identity on native HH⁰

The ordinary degree-zero cup is plain bar convolution. Its associator
is D.assoc applied to the same three cuts. The unit here is the
previously constructed Frame identity cochain, not a freely chosen
element of an abstract Hochschild model.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.NativeCup
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension
open PointRecovery.Morita.Table.Walk
universe u v
variable {k : Type u} [Field k] {A : Type v} {g : A → ℤ} (D : RawDG k g)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

private theorem nativeZeroSign :
    signOp (k:=k) g 0 = (LinearMap.id : V k A →ₗ[k] V k A) := by
  apply HHBarMap.ext_word
  intro w
  rw [signOp_word,zero_mul]
  simp [koszulSign]

private theorem castCycleSymbol {p q : ℤ} (e : p=q) (x : D.bar.cycles p) :
    symbol (cast (congrArg (fun j : ℤ => ↥(D.bar.cycles j)) e) x) = symbol x := by
  subst q
  rfl

theorem audit_native_hzero_cup_symbol (x y : D.bar.cycles (-1)) :
    symbol (auditNativeHZeroCycle D x y) = conv D (symbol x) (symbol y) := by
  have ei : (-1 : ℤ)+(-1)+1 = -1 := by decide
  have symEq : symbol (auditNativeHZeroCycle D x y) =
      symbol (auditNativeCupCycle D (p:=(-1)) (q:=(-1)) x y) :=
    castCycleSymbol D ei (auditNativeCupCycle D (p:=(-1)) (q:=(-1)) x y)
  rw [symEq,audit_native_cup_cycle_symbol D]
  change HHBarMap.conv D.mul ((symbol x).comp (signOp g 0)) (symbol y) =
    HHBarMap.conv D.mul (symbol x) (symbol y)
  rw [nativeZeroSign (k:=k) (g:=g),LinearMap.comp_id]

theorem audit_native_hzero_cup_assoc (x y z : D.bar.HH (-1)) :
    auditNativeHZeroCup D (auditNativeHZeroCup D x y) z =
      auditNativeHZeroCup D x (auditNativeHZeroCup D y z) := by
  obtain ⟨a,rfl⟩ := D.bar.cls_surjective (-1) x
  obtain ⟨b,rfl⟩ := D.bar.cls_surjective (-1) y
  obtain ⟨c,rfl⟩ := D.bar.cls_surjective (-1) z
  rw [audit_native_hzero_cup_mk D a b,audit_native_hzero_cup_mk D b c,
    audit_native_hzero_cup_mk D (auditNativeHZeroCycle D a b) c,
    audit_native_hzero_cup_mk D a (auditNativeHZeroCycle D b c)]
  apply congrArg (D.bar.cls (-1))
  apply Splice.symbol_inj
  simp only [audit_native_hzero_cup_symbol]
  exact HHBarMap.conv_assoc D.mul D.mul D.mul D.mul D.assoc (symbol a) (symbol b) (symbol c)

variable {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)

def auditNativeHZeroIdentity : D.bar.HH (-1) :=
  D.bar.cls (-1) (Paint.MonoObject.identityAt N)

private theorem unitSymbolEmpty (w : V k A) :
    symbol (Paint.MonoObject.identityAt N) w = counit k A w • N.unit.e := by
  change corestrict ((Paint.MonoObject.identityAt N).val w) =
    counit k A w • Frame.encode N 0 U.u
  rw [Paint.MonoObject.identity_const,put_read]

/-- The literal Walk identity gives the unit of this same native quotient. -/
theorem audit_native_hzero_identity_read :
    D.bar.cls (-1) (Paint.Signed.toBar N (p:=-1)
      (Paint.Signed.zeroUp (Cycle.fromCenter (Paint.MonoObject.strictUnit U)))) =
      auditNativeHZeroIdentity D N :=
  congrArg (D.bar.cls (-1)) (Paint.Signed.same_symbol N _)

theorem audit_native_hzero_cup_unit_left (x : D.bar.HH (-1)) :
    auditNativeHZeroCup D (auditNativeHZeroIdentity D N) x = x := by
  obtain ⟨a,rfl⟩ := D.bar.cls_surjective (-1) x
  rw [auditNativeHZeroIdentity,audit_native_hzero_cup_mk D]
  apply congrArg (D.bar.cls (-1))
  apply Splice.symbol_inj
  rw [audit_native_hzero_cup_symbol]
  apply LinearMap.ext
  intro w
  exact (Ordered.conv_empty_left D (symbol a) (unitSymbolEmpty D N) w).trans (N.unit.leftUnit _)

theorem audit_native_hzero_cup_unit_right (x : D.bar.HH (-1)) :
    auditNativeHZeroCup D x (auditNativeHZeroIdentity D N) = x := by
  obtain ⟨a,rfl⟩ := D.bar.cls_surjective (-1) x
  rw [auditNativeHZeroIdentity,audit_native_hzero_cup_mk D]
  apply congrArg (D.bar.cls (-1))
  apply Splice.symbol_inj
  rw [audit_native_hzero_cup_symbol]
  apply LinearMap.ext
  intro w
  exact (Ordered.conv_empty_right D (symbol a) (unitSymbolEmpty D N) w).trans (N.unit.rightUnit _)

#print axioms audit_native_hzero_cup_symbol
#print axioms audit_native_hzero_cup_assoc
#print axioms audit_native_hzero_identity_read
#print axioms audit_native_hzero_cup_unit_left
#print axioms audit_native_hzero_cup_unit_right
end HigherReconstruction.Characteristic.DiagonalBar.NativeCup
end
