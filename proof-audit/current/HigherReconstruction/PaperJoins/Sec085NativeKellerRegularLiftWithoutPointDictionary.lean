import HigherReconstruction.PaperJoins.Sec085NativeStrictKellerKarLiftOnActualDGTables
import HigherReconstruction.DiagonalSelectedTwAssembled
import HigherReconstruction.DiagonalPeriodTable
import HigherReconstruction.HHPeriodEnd

/-! A genuine one-object map at the actual algebra Q. In the three
universe levels of the complex-geometric application, enrich the singleton
in the original homogeneous pieces of Q, then raise the Hom universe on
both actual tables. The known Q-action itself is the map into SY. No
surjectivity or coordinate dictionary on all maps from the singleton,
and no comparison on regular coefficients, is an external input.
A trivial-cofibration assumption is about the actual regular inclusion,
not about an arbitrary old Perfect presentation. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open CategoryTheory HHPrimitive.COS HHBarMap.DGSide Periodic PointRecovery.Morita
open TableHomLift31 (liftTable strictConeHomLift31 componentEquiv)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
variable {k : Type} [Field k]

abbrev nativeOriginalSmallSingleton85 (D : AlgebraDG k) : Table.{0,0,1} k PUnit.{2} :=
  (Table.single (DGRight.indexed D)).full (fun _ : PUnit.{2} => ())

abbrev nativeOriginalLiftedSingleton85 (D : AlgebraDG k) : NativeLargeDGCat85 k :=
  ⟨PUnit.{2},liftTable (nativeOriginalSmallSingleton85 D)⟩

abbrev nativeOriginalLiftedWorld85 (Y : Periodic.Cat.World.{0,1} k) : NativeLargeDGCat85 k :=
  ⟨Y.O,liftTable Y.B.chain.table⟩

/-- On a homogeneous piece this is the given strict algebra map, not
a guessed map induced by its values on cohomology. -/
def nativeSmallMarkedBoothAction85 {D : AlgebraDG k} {Y : Periodic.Cat.World.{0,1} k}
    (a : KellerOneObjectAction85 D Y) :
    Table.StrictConeFunctor31 (nativeOriginalSmallSingleton85 D) Y.B.chain.table
      (fun _ : PUnit.{2} => a.pt) where
  map _ _ := {
    app _ := a.act.alg.toLinearMap.restrict (fun _ h => a.act.grade h)
    comm _ x := Subtype.ext (a.act.chain x.val).symm }
  unit _ := Subtype.ext (map_one a.act.alg)
  comp _ x y := Subtype.ext (map_mul a.act.alg x.val y.val)

def nativeLiftedMarkedBoothAction85 {D : AlgebraDG k} {Y : Periodic.Cat.World.{0,1} k}
    (a : KellerOneObjectAction85 D Y) :
    nativeOriginalLiftedSingleton85 D ⟶ nativeOriginalLiftedWorld85 Y :=
  ⟨fun _ => a.pt,strictConeHomLift31 (nativeSmallMarkedBoothAction85 a)⟩

/-- The literal map on every homogeneous chain, including the source
coefficient and contracting generators when D is the Booth quotient. -/
theorem nativeLiftedMarkedBoothActionReadsOriginal85 {D : AlgebraDG k} {Y : Periodic.Cat.World.{0,1} k}
    (a : KellerOneObjectAction85 D Y) (n : ℤ) (x : D.W n) :
    ((((nativeLiftedMarkedBoothAction85 a).strict.map PUnit.unit PUnit.unit).app n
      (componentEquiv ((nativeOriginalSmallSingleton85 D).hom PUnit.unit PUnit.unit) n x)).down).val =
      a.act.alg x.val := rfl

private theorem sameNativeStrictComponentHEq85 {S Y : NativeLargeDGCat85 k}
    {a b : S ⟶ Y} (h : a = b) (X Z : S.Obj) (n : ℤ) (x : (S.dg.hom X Z).X n) :
    HEq ((a.strict.map X Z).app n x) ((b.strict.map X Z).app n x) := by
  cases h
  rfl

/-- The selected right-regular inclusion is *defined* using the edge
of the actual marked algebra. Keller's genuine model RLP extends the
specified target Q-action as a strict functor; equality in the category
fixes objects as well as all arrows (not just the H⁰ images). -/
def nativeKellerRegularLiftWithoutPointDictionary85
    (K : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))
    {D : AlgebraDG k} {P Y : Periodic.Cat.World.{0,1} k}
    (a : KellerOneObjectAction85 D P) (psi : KellerOneObjectAction85 D Y)
    (cof : K.trivialCof (nativeLiftedMarkedBoothAction85 a))
    (fib : K.MoritaFibrant (nativeOriginalLiftedWorld85 Y)) :
    {G : nativeOriginalLiftedWorld85 P ⟶ nativeOriginalLiftedWorld85 Y //
      nativeLiftedMarkedBoothAction85 a ≫ G = nativeLiftedMarkedBoothAction85 psi} :=
  nativeStrictKellerKarLift85 K (nativeLiftedMarkedBoothAction85 a) cof
    (nativeLiftedMarkedBoothAction85 psi) fib

/-- Object equality and chain-level agreement follow from *the same*
strict lift. HEq only accommodates its actual changing object label;
there is no extra choice of an isomorphism for the marked summand. -/
theorem nativeKellerRegularLiftReadsOriginalPointAndAllChains85
    {D : AlgebraDG k} {P Y : Periodic.Cat.World.{0,1} k}
    (a : KellerOneObjectAction85 D P) (psi : KellerOneObjectAction85 D Y)
    (G : nativeOriginalLiftedWorld85 P ⟶ nativeOriginalLiftedWorld85 Y)
    (fac : nativeLiftedMarkedBoothAction85 a ≫ G = nativeLiftedMarkedBoothAction85 psi) :
    G.obj a.pt = psi.pt ∧ ∀ (n : ℤ) (x : D.W n),
      HEq ((G.strict.map a.pt a.pt).app n (componentEquiv (P.B.chain.table.hom a.pt a.pt) n
        (⟨a.act.alg x.val,a.act.grade x.property⟩ : (P.B.chain.table.hom a.pt a.pt).X n)))
        (componentEquiv (Y.B.chain.table.hom psi.pt psi.pt) n
          (⟨psi.act.alg x.val,psi.act.grade x.property⟩ : (Y.B.chain.table.hom psi.pt psi.pt).X n)) := by
  refine ⟨congrArg (fun f : nativeOriginalLiftedSingleton85 D ⟶ nativeOriginalLiftedWorld85 Y =>
    f.obj PUnit.unit) fac,?_⟩
  intro n x
  exact sameNativeStrictComponentHEq85 fac PUnit.unit PUnit.unit n
    (componentEquiv ((nativeOriginalSmallSingleton85 D).hom PUnit.unit PUnit.unit) n x)

#print axioms nativeSmallMarkedBoothAction85
#print axioms nativeLiftedMarkedBoothActionReadsOriginal85
#print axioms nativeKellerRegularLiftWithoutPointDictionary85
#print axioms nativeKellerRegularLiftReadsOriginalPointAndAllChains85
end HigherReconstruction.PeifferBar.Adjoined
end
