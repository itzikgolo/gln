module
public import GLNAll
@[expose] public section
set_option linter.all false
set_option maxHeartbeats 2400000

-- FramesSource
section

/-!
Frame independence for the solution-level shtuka construction, GLN #235 Q3.
Target: constantterm/gln, revision 9924a353b78b2920c20fdf585ae0e302d6206451.
The proof of frames_of_minimal adapts Shtuka.Small.frames (Frames.lean,
Apache-2.0), replacing the Hilbert selector by any eventually valid one.
The two cases of the window argument follow the methods of Steps.same_tensor
and Steps.core in Existence.lean. All underlying types and laws come from GLN.

The comparison is in Shtuka.Equal, defined by Fibre.Same at every admissible
box index. No literal uniqueness of frames or equality of finite flags is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Shtuka.FrameAudit
open Filter TensorProduct

variable {I : Index} {W : HeightedPlaceSystem}
  {R O M Q : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]
  [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
  {V : I → GalRep R O} {tr : O →ₗ[R] R} {s : I → ℝ} {A : I → Set GalQ}

/-- Minimal selectors need only be valid on an ultrafilter-large set. -/
theorem frames_of_minimal (hV : Small V tr)
    (hA : ∀ᶠ i in I.𝒰, ∃ g, (V i).IsFrame (V i).expo g ∧
      A i = ⋃ j, (V i).cls (V i).expo (g j)) : Frames V A := by
  obtain ⟨e, h⟩ := hV.frame
  obtain ⟨k, hk⟩ := I.exists_eq_const fun i => Fin.ofNat (e + 1) (V i).expo
  refine ⟨k, ?_⟩
  filter_upwards [h, hk, hA] with i ⟨g, f⟩ eq ha
  have he : (k : ℕ) = (V i).expo := eq ▸ Nat.mod_eq_of_lt (Nat.lt_succ_of_le f.expo.1)
  rw [he]
  exact ha

/-- Replace only the family of frame sets, leaving the original window intact. -/
def tensorAt (W : HeightedPlaceSystem) (V : I → GalRep R O) (A : I → Set GalQ)
    (s : I → ℝ) (Y : I → W.Boxes R M) : I → W.Boxes R (O ⊗[R] M) :=
  fun i n t => (V i).spread W (A i) (GalRep.win n) (s i) (Y i n t)

def zAt (W : HeightedPlaceSystem) (V : I → GalRep R O) (A : I → Set GalQ)
    (s : I → ℝ) : I → W.Boxes R O :=
  transport (TensorProduct.rid R O) (tensorAt W V A s fun _ => W.β R)

theorem zAt_chosen (W : HeightedPlaceSystem) (V : I → GalRep R O) (s : I → ℝ) :
    zAt W V (fun i => (V i).frame) s = Z W V s := rfl

section Windows

variable [Chebotarev] [HeightAverageLaws] [StateTheory] [ElementFunctorNoiseTheory]
  [Nakayama] [HasCross W] [HasShort W]

/-- The diagonal window win(n) may fail admissibility.
In that branch the input box and both spreads are Same to zero. -/
theorem equal_tensorAt [Module.Free R M] [Module.Finite R M] {Y : I → W.Boxes R M}
    (hV : Small V tr) (hA : Frames V A) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) :
    Equal (W.generic I) (tensorAt W V A s Y) (tensor W V s Y) := by
  have := hV.free
  have := hV.finite
  have := hV.nontrivial
  intro n t hn ht
  rcases hn.admissible_or with hx | hz
  · exact Steps.same_tensor hV hA hx hs (standard_self hs) hY hn ht
  · obtain ⟨k, hk⟩ := hA.stable
    have z := Steps.box_zero (hY.box n t hn ht) ht hz
    have hAlt : ∀ᶠ i in I.𝒰, ∃ l, (V i).Stable l (A i) :=
      hk.mono fun _ h => ⟨k, h⟩
    have hSel : ∀ᶠ i in I.𝒰, ∃ l, (V i).Stable l (V i).frame :=
      .of_forall fun i => ⟨_, (V i).stable_frame⟩
    exact (hV.same_average_zero hAlt z (fun i => GalRep.win (n i)) s).trans
      (hV.same_average_zero hSel z (fun i => GalRep.win (n i)) s).symm

/-- Compare with the chosen shtuka on any fibre, including the generic one. -/
theorem equal_zAt (φ : W.Fibre I) (hV : Small V tr) (hA : Frames V A)
    (hs : ∀ i, 0 < s i) : Equal φ (zAt W V A s) (Z W V s) := by
  have := hV.finite
  have h := equal_tensorAt hV hA hs (lowLattice_β W R s)
  exact (h.transport (TensorProduct.rid R O)).fibre φ

theorem minimal_selectors_equal (φ : W.Fibre I) (hV : Small V tr)
    (hs : ∀ i, 0 < s i) {B : I → Set GalQ}
    (hA : ∀ᶠ i in I.𝒰, ∃ g, (V i).IsFrame (V i).expo g ∧
      A i = ⋃ j, (V i).cls (V i).expo (g j))
    (hB : ∀ᶠ i in I.𝒰, ∃ g, (V i).IsFrame (V i).expo g ∧
      B i = ⋃ j, (V i).cls (V i).expo (g j)) :
    Equal φ (zAt W V A s) (zAt W V B s) :=
  (equal_zAt φ hV (frames_of_minimal hV hA) hs).trans
    (equal_zAt φ hV (frames_of_minimal hV hB) hs).symm

end Windows

section Consequences

variable {φ : W.Fibre I} {Y Y' : I → W.Boxes R M} [Module.Finite R M]

theorem vec_iff (h : Equal φ Y Y') (x : I → M) (a : ℝ) :
    φ.Vec Y x a ↔ φ.Vec Y' x a := by
  unfold Fibre.Vec
  constructor
  · exact fun b => (Equal.refl (φ := φ) (fun _ => W.β R)).congr h b
  · exact fun b => (Equal.refl (φ := φ) (fun _ => W.β R)).congr h.symm b

theorem closed_of_equal (h : Equal φ Y Y') {g : I → M →ₗ[R] Q} (c : φ.Closed Y g) :
    φ.Closed Y' g := by
  obtain ⟨P, aP, mP, fP, nP, D, f, a, l, b, h₁, h₂⟩ := c
  exact ⟨P, aP, mP, fP, nP, D, f, a, l, h.congr (Equal.refl D) b, h₁, h₂⟩

theorem closed_iff (h : Equal φ Y Y') (g : I → M →ₗ[R] Q) :
    φ.Closed Y g ↔ φ.Closed Y' g :=
  ⟨closed_of_equal h, closed_of_equal h.symm⟩

variable [StateTheory] [NoisesExist]

/-- On states, Same gives equality of the actual noise subgroups. -/
theorem noise_eq (h : Equal φ Y Y') (l : φ.IsLattice Y)
    {n t : I → ℕ} (hn : I.Modulus n) (ht : t ≤ n) :
    (φ.N fun i => Y i (n i) (t i)) = (φ.N fun i => Y' i (n i) (t i)) := by
  have e := h n t hn ht
  have a := (l.box n t hn ht).toState
  have b := a.congr e
  exact le_antisymm ((a.N_le_iff b).2 (a.self.congr (.refl _) e))
    ((b.N_le_iff a).2 (a.self.congr e (.refl _)))

theorem partMod_eq (h : Equal φ Y Y') (l : φ.IsLattice Y) (g : I → M →ₗ[R] Q)
    {n t : I → ℕ} (hn : I.Modulus n) (ht : t ≤ n) :
    φ.partMod Y g n t = φ.partMod Y' g n t := by
  unfold Fibre.partMod
  rw [noise_eq h l hn ht]

theorem ball_eq (h : Equal φ Y Y') (l : φ.IsLattice Y) (a : ℝ) :
    φ.ball Y a = φ.ball Y' a := by
  unfold Fibre.ball
  refine iInf_congr fun n => iInf_congr fun t => iInf_congr fun hn =>
    iInf_congr fun ht => iInf_congr fun _ => ?_
  rw [noise_eq h l hn ht]

theorem spans_iff (h : Equal φ Y Y') (l : φ.IsLattice Y) (g : I → M →ₗ[R] Q)
    {κ : Type} [Fintype κ] (x : κ → I → M) (τ : κ → ℝ) (T : ℝ) :
    φ.Spans Y g x τ T ↔ φ.Spans Y' g x τ T := by
  have hb := ball_eq h l
  constructor
  · intro p
    refine ⟨p.mem, fun j => (vec_iff h _ _).mp (p.vec j), p.independent, ?_, p.direct, ?_⟩
    · intro T' y hT hy hg
      rw [← hb T'] at hy
      exact p.span hT hy hg
    · rw [← hb T]
      exact p.stable
  · intro p
    refine ⟨p.mem, fun j => (vec_iff h _ _).mpr (p.vec j), p.independent, ?_, p.direct, ?_⟩
    · intro T' y hT hy hg
      rw [hb T'] at hy
      exact p.span hT hy hg
    · rw [hb T]
      exact p.stable

end Consequences

#print axioms frames_of_minimal
#print axioms equal_tensorAt
#print axioms minimal_selectors_equal
#print axioms vec_iff
#print axioms closed_iff
#print axioms noise_eq
#print axioms partMod_eq
#print axioms ball_eq
#print axioms spans_iff

end ShtukaTheory.Shtuka.FrameAudit
end

end

-- Lang235
section

/-! The three tests involving Z in LangTheoremOverIntegers, with a
universally quantified alternative family. Only the choice of frame changes.
The reverse implication takes the canonical family. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
noncomputable section
open Filter
namespace ShtukaTheory.Shtuka.FrameAudit

def LangAllFrames [NoisesExist] (W : HeightedPlaceSystem) : Prop :=
  ∀ (I : Index) (R O Q : Type) [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup Q] [Module R Q]
    [Module.Free R Q] [Module.Finite R Q] (V : I → GalRep R O) (tr) (g : I → O →ₗ[R] Q) (ω : I → W.Place),
    Small V tr → GoodPlace W V ω → (∀ᶠ i in I.𝒰, Function.Surjective (g i)) →
    (∀ᶠ i in I.𝒰, ∀ z, g i z = 0 → Commute ((V i).ρ (W.frob (ω i))) z) →
    ∀ A : I → Set GalQ, Frames V A →
    (W.fibre I ω 0).Closed (zAt W V A 1) g →
    (∀ T > 0, ∃ ν₀, ∀ n t ν, I.PowSize R n ν → ν₀ ≤ ν → t ≤ n → I.PowSize R t T →
      ∀ s : I → ℝ, (∀ i, 1 ≤ s i) → (∀ᶠ i in I.𝒰, s i ≤ W.char (ω i)) →
      (W.fibre I ω 0).partMod (zAt W V A s) g n t = (W.fibre I ω 0).partMod (zAt W V A 1) g n t) →
    ∃ (k : ℕ) (x : Fin k → I → O) (τ : Fin k → ℝ), ∀ T, (W.fibre I ω 0).Spans (zAt W V A 1) g x τ T

variable {W : HeightedPlaceSystem} [Chebotarev] [HeightAverageLaws] [StateTheory]
    [ElementFunctorNoiseTheory] [Nakayama] [HasCross W] [HasShort W] [W.HasShtukas]

theorem lang_iff_all_frames : LangTheoremOverIntegers W ↔ LangAllFrames W := by
  constructor
  · intro H I R O Q _ _ _ _ _ _ _ _ V tr g ω sm good onto comm A ha closed period
    have := sm.finite
    have zf := HeightedPlaceSystem.HasShtukas.zFacts (W := W) sm
    have l := zf.lattice (s := 1) 0 (fun _ => one_pos) good
    have e := (equal_zAt (W.fibre I ω 0) sm ha (s := 1) (fun _ => one_pos)).symm
    have C := (closed_iff e g).mpr closed
    suffices p : ∀ T > 0, ∃ ν₀, ∀ n t ν, I.PowSize R n ν → ν₀ ≤ ν → t ≤ n → I.PowSize R t T →
        ∀ s : I → ℝ, (∀ i, 1 ≤ s i) → (∀ᶠ i in I.𝒰, s i ≤ W.char (ω i)) →
        (W.fibre I ω 0).partMod (Z W V s) g n t = (W.fibre I ω 0).partMod (Z W V 1) g n t by
      obtain ⟨k,x,τ,h⟩ := H I R O Q V tr g ω sm good onto comm C p
      exact ⟨k,x,τ,fun T => (spans_iff e l g x τ T).mp (h T)⟩
    intro T ht
    obtain ⟨ν₀, hp⟩ := period T ht
    refine ⟨ν₀, ?_⟩
    intro n t ν hn hν le hsize s hs hmax
    have pos : ∀ i, 0 < s i := fun i => one_pos.trans_le (hs i)
    have es := (equal_zAt (W.fibre I ω 0) sm ha pos).symm
    have ls := zf.lattice 0 pos good
    rw [partMod_eq es ls g hn.modulus le, partMod_eq e l g hn.modulus le]
    exact hp n t ν hn hν le hsize s hs hmax
  · intro H I R O Q _ _ _ _ _ _ _ _ V tr g ω sm good onto comm
    exact H I R O Q V tr g ω sm good onto comm _ sm.frames

#print axioms lang_iff_all_frames
#check @lang_iff_all_frames
end ShtukaTheory.Shtuka.FrameAudit
end

end

