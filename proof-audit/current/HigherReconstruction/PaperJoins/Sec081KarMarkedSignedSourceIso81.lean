import HigherReconstruction.PaperJoins.Sec081ActualCommonOldKarMcKayChoice81
import HigherReconstruction.GKExtended
import D5ActualOriginalKMFullAffineMomentBaseAlgEquiv
import D5ActualContractionGammaHomCompSpecMap
import D5ActualBundleTransportEndContractionScalar
import D5ActualBundleStructureIsoAlongIso
import Mathlib.Algebra.Algebra.Opposite

/-! Kar19 at its own basic bundle and its own trace-zero parameter projection.
The input identifies the named Kar model geometrically (a marked old graph and
its map to the trace-zero Cartan base). No End-algebra presentation of a sheaf
on independentOldRawScheme appears among the premises. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.KarMarkedSourceIso81
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HROriginalKMPrincipalRingScheme
open Moment.Transfer.Extending

universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

section SourceCoefficientTransport
variable {R S T : Type u} [CommRing R] [CommRing S] [Ring T] [Algebra R T]
variable (f : S →+* R) {b : Weyl.Vec R} (D : Extended b T) (c : Weyl.Vec S)

private theorem restrictCartan_smul (s : S) (x : T) :
    letI : Algebra S T := Algebra.compHom T f
    s • x = f s • x := by
  letI : Algebra S T := Algebra.compHom T f
  simp only [Algebra.smul_def]; rfl

def pullMarkedCoefficients (h : ∀ j, f (c j) = b j) :
    letI : Algebra S T := Algebra.compHom T f
    Extended c T := by
  letI : Algebra S T := Algebra.compHom T f
  exact
    { E := D.E
      X := D.X
      U := D.U
      Z := D.Z
      ortho := D.ortho
      source := D.source
      target := D.target
      sourceU := D.sourceU
      targetU := D.targetU
      sourceZ := D.sourceZ
      targetZ := D.targetZ
      extra := by simpa only [restrictCartan_smul f, map_neg, map_add, h] using D.extra
      first := by simpa only [restrictCartan_smul f, map_sub, h] using D.first
      second := by simpa only [restrictCartan_smul f, map_sub, h] using D.second
      fork := by simpa only [restrictCartan_smul f, map_sub, h] using D.fork
      pos := by simpa only [restrictCartan_smul f, map_neg, map_sub, h] using D.pos
      neg := by simpa only [restrictCartan_smul f, map_neg, map_add, h] using D.neg
      one := D.one }

end SourceCoefficientTransport

variable {R S A A' : Type u} [CommRing R] [CommRing S]
  [Ring A] [Ring A'] [Algebra R A] [Algebra R A']

def imageDiagram {b : Weyl.Vec R} (D : Extended b A) (f : A →ₐ[R] A') : Extended b A' where
  E j := f (D.E j)
  X a := f (D.X a)
  U := f D.U
  Z := f D.Z
  ortho j l := by
    by_cases hjl : j = l
    · simpa only [map_mul, if_pos hjl] using congrArg (fun x => f x) (D.ortho j l)
    · simpa only [map_mul, map_zero, if_neg hjl] using congrArg (fun x => f x) (D.ortho j l)
  source a := by simpa only [map_mul] using congrArg (fun x => f x) (D.source a)
  target a := by simpa only [map_mul] using congrArg (fun x => f x) (D.target a)
  sourceU := by simpa only [map_mul] using congrArg (fun x => f x) D.sourceU
  targetU := by simpa only [map_mul] using congrArg (fun x => f x) D.targetU
  sourceZ := by simpa only [map_mul] using congrArg (fun x => f x) D.sourceZ
  targetZ := by simpa only [map_mul] using congrArg (fun x => f x) D.targetZ
  extra := by simpa only [map_mul, map_smul] using congrArg (fun x => f x) D.extra
  first := by simpa only [map_mul, map_smul] using congrArg (fun x => f x) D.first
  second := by simpa only [map_mul, map_sub, map_smul] using congrArg (fun x => f x) D.second
  fork := by simpa only [map_mul, map_add, map_sub, map_smul] using congrArg (fun x => f x) D.fork
  pos := by simpa only [map_mul, map_neg, map_smul] using congrArg (fun x => f x) D.pos
  neg := by simpa only [map_mul, map_neg, map_smul] using congrArg (fun x => f x) D.neg
  one := by simpa only [map_add, map_one] using congrArg (fun x => f x) D.one

theorem imageDiagram_universal {b : Weyl.Vec R} (D : Extended b A)
    (hD : Universal D) (e : A ≃ₐ[R] A') : Universal (imageDiagram D e.toAlgHom) := by
  intro T _ _ H
  obtain ⟨f, hf, huniq⟩ := hD H
  refine ⟨f.comp e.symm.toAlgHom, ?_, ?_⟩
  · rcases hf with ⟨hE,hX,hU,hZ⟩
    exact ⟨fun i => by simpa [imageDiagram] using hE i,
      fun a => by simpa [imageDiagram] using hX a,
      by simpa [imageDiagram] using hU, by simpa [imageDiagram] using hZ⟩
  · intro g hg
    have eqn : g.comp e.toAlgHom = f := huniq (g.comp e.toAlgHom) hg
    apply AlgHom.ext
    intro x
    simpa using DFunLike.congr_fun eqn (e.symm x)

theorem universal_restrict_equivalent_parameter {b : Weyl.Vec R}
    (e : S ≃+* R) (D : Extended b A) (hD : Universal D)
    (c : Weyl.Vec S) (hc : ∀ i, e (c i) = b i) :
    letI : Algebra S A := Algebra.compHom A e.toRingHom
    Universal (pullMarkedCoefficients e.toRingHom D c hc) := by
  letI : Algebra S A := Algebra.compHom A e.toRingHom
  intro T _ instST H
  letI : Algebra R T := Algebra.compHom T e.symm.toRingHom
  have hb : ∀ i, e.symm (b i) = c i := fun i => by rw [← hc i, e.symm_apply_apply]
  let HR : Extended b T := pullMarkedCoefficients e.symm.toRingHom H b hb
  obtain ⟨f,hf,uniq⟩ := hD HR
  let fs : A →ₐ[S] T := by
    refine { f.toRingHom with commutes' := ?_ }
    intro s
    change f (algebraMap R A (e s)) = algebraMap S T s
    exact (f.commutes (e s)).trans
      (congrArg (algebraMap S T) (e.symm_apply_apply s))
  refine ⟨fs, hf, ?_⟩
  intro g hg
  let gr : A →ₐ[R] T := by
    refine { g.toRingHom with commutes' := ?_ }
    intro r
    change g (algebraMap R A r) = algebraMap S T (e.symm r)
    calc
      _ = g (algebraMap R A (e (e.symm r))) :=
        congrArg (fun x => g (algebraMap R A x)) (e.apply_symm_apply r).symm
      _ = _ := g.commutes (e.symm r)
  have eqn : gr = f := uniq gr hg
  exact AlgHom.ext (fun x => DFunLike.congr_fun eqn x)

def opImage (e : A ≃ₐ[R] A') : Aᵐᵒᵖ ≃ₐ[R] A'ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (AlgHom.op e.toAlgHom) (AlgHom.op e.symm.toAlgHom)
    (by apply AlgHom.ext; intro x; apply MulOpposite.unop_injective; exact e.apply_symm_apply _)
    (by apply AlgHom.ext; intro x; apply MulOpposite.unop_injective; exact e.symm_apply_apply _)

variable (K : Type u) [Field K] [CharZero K]

/-- Exact six-to-five change of ring, hence not an unspecified relabelling. -/
def signedCartan : Weyl.Vec (ActualCBHAffineTraceBase K) :=
  fun i => (originalKMFullAffineMomentBaseAlgEquiv K).symm (MvPolynomial.X i)

/-- An independently given geometric model of the chosen (not an arbitrary
different-chamber) simultaneous resolution, identified over the real wire.
The old graph closure theorem gives both last fields from affine/dense data.
There are no sheaves, End, idempotents or target conclusions in this record. -/
structure OverWire where
  carrier : Scheme.{u}
  wire : carrier ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K))
  independentIso : independentOldRawScheme K ≅ carrier
  independentIso_wire : independentIso.hom ≫ wire = independentOldRawWireProjection K

variable {K} (G : OverWire K)

abbrev transportedBundle (U : G.carrier.Modules) :=
  (nativeActualBundleTransportAlongIso G.independentIso).obj U

/-- The trace-zero parameter projection determined by the signed Cartan map on
the original affine wire. It involves the geometric scheme alone, no bundle. -/
def readNamedParameter :
    G.carrier ⟶ Spec (CommRingCat.of (ActualCBHAffineTraceBase K)) :=
  G.wire ≫ Spec.map (CommRingCat.ofHom ((originalBToSurface K).comp
    (originalKMFullAffineMomentBaseAlgEquiv K).toRingEquiv.toRingHom))

def sourceCartanEnd (U : G.carrier.Modules) :
    Algebra (OriginalParameters K) (End U) :=
  nativeActualGlobalEndBaseAlgebra
    ((nativeActualContractionGammaHom G.wire).comp (originalBToSurface K)) U

def namedToOldEnd (U : G.carrier.Modules) :
    letI := sourceCartanEnd G U
    letI := nativeActualOldCartanEndAlgebra (transportedBundle G U)
    End U ≃ₐ[OriginalParameters K] End (transportedBundle G U) := by
  letI := sourceCartanEnd G U
  letI := nativeActualOldCartanEndAlgebra (transportedBundle G U)
  let e := G.independentIso
  have sq : e.inv ≫ independentOldRawWireProjection K = G.wire := by
    rw [← G.independentIso_wire]
    exact e.inv_hom_id_assoc _
  refine { nativeActualTransportEndEquiv e U with commutes' := ?_ }
  intro b
  exact nativeActualTransportEndEquiv_contractionScalar e U (independentOldRawWireProjection K)
    G.wire sq ((originalBToSurface K) b)

variable (ρ : G.carrier ⟶ Spec (CommRingCat.of (ActualCBHAffineTraceBase K)))

/-- This is the coefficient action on the source of Kar19, through its genuine
map ρ to Spec(H_Γ); it is not defined by the action on the target sheaf. -/
def sourceTraceEnd (U : G.carrier.Modules) : Algebra (ActualCBHAffineTraceBase K) (End U) :=
  nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom ρ) U

theorem readNamedParameter_gamma (hρ : ρ = readNamedParameter G) (b : OriginalParameters K) :
    nativeActualContractionGammaHom ρ ((originalKMFullAffineMomentBaseAlgEquiv K).symm b) =
    nativeActualContractionGammaHom G.wire (originalBToSurface K b) := by
  rw [hρ, readNamedParameter, nativeActualContractionGammaHom_compSpecMap]
  exact congrArg (fun r => nativeActualContractionGammaHom G.wire (originalBToSurface K r))
    ((originalKMFullAffineMomentBaseAlgEquiv K).apply_symm_apply b)

/-- Here P is an independent marked affine preprojective algebra: the call
below additionally requires a universal diagram on P at exactly signedCartan K.
Thus this is just a model-independent characterization of the trace path algebra,
not permission to substitute an unproved marked End on the target. -/
def readNamedKarOverCartan {P : Type u} [Ring P] [Algebra (ActualCBHAffineTraceBase K) P]
    (U : G.carrier.Modules) (hρ : ρ = readNamedParameter G)
    (α : letI := sourceTraceEnd G ρ U
         P ≃ₐ[ActualCBHAffineTraceBase K] (End U)ᵐᵒᵖ) :
    letI : Algebra (OriginalParameters K) P :=
      Algebra.compHom P (originalKMFullAffineMomentBaseAlgEquiv K).symm.toRingEquiv.toRingHom
    letI := sourceCartanEnd G U
    P ≃ₐ[OriginalParameters K] (End U)ᵐᵒᵖ := by
  letI : Algebra (OriginalParameters K) P :=
    Algebra.compHom P (originalKMFullAffineMomentBaseAlgEquiv K).symm.toRingEquiv.toRingHom
  letI := sourceCartanEnd G U
  letI := sourceTraceEnd G ρ U
  refine { α.toRingEquiv with commutes' := ?_ }
  intro b
  let t := (originalKMFullAffineMomentBaseAlgEquiv K).symm b
  change α (algebraMap (ActualCBHAffineTraceBase K) P t) =
    MulOpposite.op (nativeActualGlobalEnd_scalarRingHom U
      (nativeActualContractionGammaHom G.wire (originalBToSurface K b)))
  refine (α.commutes t).trans ?_
  exact congrArg (fun q => MulOpposite.op (nativeActualGlobalEnd_scalarRingHom U q))
    (readNamedParameter_gamma G ρ hρ b)

private theorem carrySplit {X Y : Scheme.{u}}
    (ε : X ≅ Y) {T : Y.Modules}
    (o : (nativeActualBundleTransportAlongIso ε).obj (nativeStructureModule Y) ≅ nativeStructureModule X)
    (j : nativeStructureModule Y ⟶ T) (p : T ⟶ nativeStructureModule Y)
    (e₀ : T ⟶ T) (split : j ≫ p = 𝟙 _) (mark : p ≫ j = e₀) :
    ∃ (j' : nativeStructureModule X ⟶ (nativeActualBundleTransportAlongIso ε).obj T)
      (p' : (nativeActualBundleTransportAlongIso ε).obj T ⟶ nativeStructureModule X),
      j' ≫ p' = 𝟙 _ ∧ p' ≫ j' = (nativeActualBundleTransportAlongIso ε).map e₀ := by
  let F := nativeActualBundleTransportAlongIso ε
  refine ⟨o.inv ≫ F.map j, F.map p ≫ o.hom, ?_, ?_⟩
  · calc
      _ = o.inv ≫ F.map (j ≫ p) ≫ o.hom := by simp only [Functor.map_comp, Category.assoc]
      _ = o.inv ≫ F.map (𝟙 (nativeStructureModule Y)) ≫ o.hom := by rw [split]
      _ = o.inv ≫ (𝟙 (F.obj (nativeStructureModule Y))) ≫ o.hom :=
        congrArg (fun q => o.inv ≫ q ≫ o.hom) (F.map_id (nativeStructureModule Y))
      _ = _ := by rw [Category.id_comp, o.inv_hom_id]
  · calc
      _ = F.map p ≫ (o.hom ≫ o.inv) ≫ F.map j := by simp only [Category.assoc]
      _ = _ := by rw [o.hom_inv_id, Category.id_comp, ← Functor.map_comp, mark]


/-- Pull the source Kar/VdB splitting and its genuine point e₀ through the
isomorphism deduced from the marked dense old graph. No target Kar is assumed.
For the paper use K = ℂ. -/
theorem oldMarkedChoice_of_namedKarOverWireIso
    {P : Type u} [Ring P] [Algebra (ActualCBHAffineTraceBase K) P]
    (D : Extended (signedCartan K) P) (hD : Universal D)
    (hρ : ρ = readNamedParameter G) (U : G.carrier.Modules)
    (j : nativeStructureModule G.carrier ⟶ U)
    (p : U ⟶ nativeStructureModule G.carrier)
    (hs : j ≫ p = 𝟙 _)
    (α : letI := sourceTraceEnd G ρ U
         P ≃ₐ[ActualCBHAffineTraceBase K] (End U)ᵐᵒᵖ)
    (h₀ : MulOpposite.unop (α (D.E none)) = p ≫ j) :
    Nonempty (NativeActualOriginalKarMarkedChoice (transportedBundle G U)) := by
  let f := (originalKMFullAffineMomentBaseAlgEquiv K).symm.toRingEquiv
  letI : Algebra (OriginalParameters K) P := Algebra.compHom P f.toRingHom
  letI := sourceTraceEnd G ρ U
  letI := sourceCartanEnd G U
  letI := nativeActualOldCartanEndAlgebra (transportedBundle G U)
  let e := G.independentIso
  let E := namedToOldEnd G U
  let r := readNamedKarOverCartan G ρ U hρ α
  let Φ := r.trans (opImage E)
  let D₀ := pullMarkedCoefficients f.toRingHom D
    (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) (fun _ => rfl)
  have hD₀ : Universal D₀ := universal_restrict_equivalent_parameter
    f D hD (MvPolynomial.X : Weyl.Vec (OriginalParameters K)) (fun _ => rfl)
  obtain ⟨j',p',split',mark'⟩ := carrySplit
    e (nativeActualBundleStructureIsoAlongIso e) j p (p ≫ j) hs rfl
  refine ⟨{ unit := j', projection := p', isSplit := split',
            namedOpposite := imageDiagram D₀ Φ.toAlgHom,
            namedUniversal := imageDiagram_universal D₀ hD₀ Φ,
            namedFree := ?_ }⟩
  change E (MulOpposite.unop (α (D.E none))) = p' ≫ j'
  rw [h₀]
  exact mark'.symm

#print axioms universal_restrict_equivalent_parameter
#print axioms namedToOldEnd
#print axioms readNamedKarOverCartan
#print axioms oldMarkedChoice_of_namedKarOverWireIso
end HigherReconstruction.D5ActualAffine.KarMarkedSourceIso81
end
