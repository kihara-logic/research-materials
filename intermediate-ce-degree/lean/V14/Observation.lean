module
public import V14.Rows

@[expose] public section

/-!
# Detecting an earlier bounded witness with one more quantifier

A bounded matrix (`BF`) is evaluated over hereditarily finite sets with
an optional oracle on positive ordinal triples. Put H_t = ⌊t/16⌋.
The event E(e,i,t) says t ≥ 64 and some tuple w fits along with e,i
in V_(H_t) and satisfies the matrix with the stage-t oracle. Delete i
and its height test for the jump application. Compare `event_iff` below
with `event2_iff` in V14/Test.lean.

Read `Inspects` → `DepthComparison.certificate` → `observingSentence` →
`observe_spec` → `lemma6`. For the construction of the assumed formula f read V14/Test.lean
and follow `Library.stageTest_spec` back through V14/Compile.lean. For either
application `DepthComparison.boundary` identifies the first success b.
The sentence is true exactly at s > b, even if a witness later fails,
because the certificate still checks the oracle of its original stage.
If no success occurs the existential in `OneMore` stays false everywhere.
-/

namespace V14Audit
open HFSplit Paper Classical
noncomputable section
set_option maxHeartbeats 2000000

/- §3.1. A matrix in the language of HF with a ternary oracle.
   Bounded universal quantification and disjunction are abbreviations. -/
inductive BF : ℕ → Type
  | eq {m} (i j : Fin m) : BF m
  | mem {m} (i j : Fin m) : BF m
  | ask {m} (i j k : Fin m) : BF m
  | neg {m} (p : BF m) : BF m
  | conj {m} (p q : BF m) : BF m
  | exIn {m} (j : Fin m) (p : BF (m+1)) : BF m

def atomX (A : Oracle) (x y z : ℕ) :=
  ∃ a, ord (Q a) = x ∧ ord (N a) = y ∧ ord (K a) = z ∧ A a

def BF.sat (D : ℕ → Prop) (A : Oracle) {m : ℕ} (v : Fin m → ℕ) : BF m → Prop
  | .eq i j => v i = v j
  | .mem i j => (v j).testBit (v i) = true
  | .ask i j k => atomX A (v i) (v j) (v k)
  | .neg p => ¬ p.sat D A v
  | .conj p q => p.sat D A v ∧ q.sat D A v
  | .exIn j p => ∃ x, D x ∧ (v j).testBit x = true ∧ p.sat D A (Fin.cons x v)

/-- All three decoded coordinates must be below h. The single natural
number used to encode their triple need not be below h. -/
def Agree (h : ℕ) (A B : Oracle) :=
  ∀ a, Q a < h → N a < h → K a < h → (A a ↔ B a)

/-- Δ₀-absoluteness with a change of oracle. A bounded quantifier ranges
over the same members on both sides. An oracle atom on a nonordinal or
zero coordinate is false. The biconditional also handles negation. -/
theorem absolute {m h} (p : BF m) {v : Fin m → ℕ}
    (hv : ∀ i, v i < level h) {A B} (hab : Agree h A B) :
    p.sat (fun x => x < level h) A v ↔ p.sat (fun _ => True) B v := by
  induction p with
  | eq | mem => rfl
  | ask i j k =>
    simp only [BF.sat,atomX]
    apply exists_congr;intro a
    apply and_congr_right;intro hq
    apply and_congr_right;intro hn
    apply and_congr_right;intro hk
    apply hab a <;> apply ord_mem.mp
    · rw [hq];exact hv i
    · rw [hn];exact hv j
    · rw [hk];exact hv k
  | neg p ih => exact not_congr (ih hv)
  | conj p q ih jh => exact and_congr (ih hv) (jh hv)
  | exIn j p ih =>
    simp only [BF.sat,true_and]
    apply exists_congr;intro x
    by_cases hx : (v j).testBit x = true
    · have hl := (mem_smaller hx).trans (hv j)
      have hu : ∀ i, (Fin.cons x v : Fin _ → ℕ) i < level h := by
        intro i;cases i using Fin.cases <;> simp [hl,hv]
      simp only [hl,hx,true_and]
      exact ih hu
    · simp [hx]

theorem transfer {m h} (p : BF m) {v : Fin m → ℕ} (hv : ∀ i, v i < level h)
    {A B} (hab : Agree h A B) :
    p.sat (fun _ => True) A v ↔ p.sat (fun _ => True) B v :=
  (absolute p hv (A := A) (B := A) (fun _ _ _ _ => Iff.rfl)).symm.trans (absolute p hv hab)

def env {n} (e : ℕ) (w : Fin n → ℕ) : Fin (n+1) → ℕ := Fin.cons (ord e) w
def small {n} (e : ℕ) (w : Fin n → ℕ) (h : ℕ) := ∀ j, env e w j < level h

theorem height_exists {n} (e) (w : Fin n → ℕ) : ∃ h, small e w h := by
  refine ⟨Finset.univ.sup (env e w) + 1,?_⟩
  intro j
  have hle : env e w j ≤ Finset.univ.sup (env e w) :=
    Finset.le_sup (f := env e w) (Finset.mem_univ j)
  exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (level_strict.id_le _)

def height {n} (e) (w : Fin n → ℕ) := Nat.find (height_exists e w)
theorem height_iff {n e h} {w : Fin n → ℕ} :
    height e w ≤ h ↔ small e w h := by
  constructor
  · intro hle j
    exact (Nat.find_spec (height_exists e w) j).trans_le (level_strict.monotone hle)
  · exact fun hv => Nat.find_min' _ hv

/- The abstract preservation argument is instantiated with a concrete
   Δ₀ matrix. Its size measure is now the least level containing the input
   and the witness tuple, exactly the stage convention in (2). -/
/-- The required meaning of Test(e,U) before inserting the input numeral.
The concrete construction is Library.inspect1 or Library.inspect2. -/
def Inspects (E : ℕ → ℕ → ℕ → Prop) (f : Form 2) :=
  ∀ s, 0 < s → ∀ e, ord e < size s → ∀ U < size s,
    (f.sat (size s) [ord e,U] ↔
      ∃ t < s, ∃ i, 0 < i ∧ i ≤ t ∧ U = domain i ∧ E e i t)

/-- Lemma 6 as used twice below. The constant is fixed before the input
and θ. A single sentence ψ must work simultaneously at every s ≥ 1. -/
def OneMore (E : ℕ → ℕ → ℕ → Prop) (c : ℕ) :=
  ∀ e r, e+c ≤ r → ∀ θ : Form 0, θ.depth ≤ r →
    ∃ ψ : Form 0, ψ.depth ≤ r+1 ∧ ∀ s, 0 < s →
      (ψ.holds s ↔ ∃ t < s, ∃ i, 0 < i ∧ i ≤ t ∧ θ.holds i ∧ E e i t)

end
end V14Audit

namespace DepthComparison
open HFSplit V14Audit
def checkFormula (f : Form 2) (e : ℕ) : Form 1 := .ex (.conj (.num e 1) f)

/-- (3) Bind the ordinal naming e. A successful stage t < s already implies
that e fits in V_(2s). Thus adding Num_e loses no successful observation. -/
theorem certificate {E f} (hf : Inspects E f)
    (hb : ∀ e i t, E e i t → e ≤ t/16) (e : ℕ) :
    (checkFormula f e).depth = 1 + max (e+1) f.depth ∧
    (checkFormula f e).depth ≤ e + (2 + f.depth) ∧
    ∀ s, 0 < s → ∀ U < size s, (checkFormula f e).sat (size s) [U] ↔
      ∃ t < s, ∃ i, 0 < i ∧ i ≤ t ∧ U = domain i ∧ E e i t := by
  refine ⟨by simp only [checkFormula,Form.depth,Form.depth_num];omega,
    by simp only [checkFormula,Form.depth,Form.depth_num];omega,?_⟩
  intro s hs U hU
  constructor
  · rintro ⟨x,hx,hn,ht⟩
    obtain rfl := (Form.sat_num e 1 _ x [U] hx).mp hn
    exact (hf s hs e hx U hU).mp ht
  · rintro ⟨t,ht,i,hi,hit,hu,he⟩
    have hx : ord e < size s := ord_lt (by have := hb _ _ _ he; omega : e < 2*s)
    exact ⟨_,hx,(Form.sat_num e 1 _ _ [U] hx).mpr rfl,
      (hf s hs e hx U hU).mpr ⟨t,ht,i,hi,hit,hu,he⟩⟩

/-- Independence of theta from the game bound: given the inspection
    property there is no upper constraint on r, even at small s. -/
theorem boundary {E : ℕ → ℕ → ℕ → Prop} {c e r : ℕ} {θ : Form 0}
    (h6 : OneMore E c) (hr : e+c ≤ r) (hd : θ.depth ≤ r)
    {b : ℕ} (first : ∀ t, (∃ i, 0 < i ∧ i ≤ t ∧ θ.holds i ∧ E e i t) → b ≤ t)
    (hit : ∃ i, 0 < i ∧ i ≤ b ∧ θ.holds i ∧ E e i b) :
    ∃ ψ : Form 0, ψ.depth ≤ r+1 ∧ ∀ s, 0 < s → (ψ.holds s ↔ b < s) := by
  obtain ⟨ψ,hψ,h⟩ := h6 _ _ hr _ hd
  refine ⟨ψ,hψ,fun s hs => ?_⟩
  rw [h s hs]
  exact ⟨fun ⟨t,ht,hh⟩ => (first t hh).trans_lt ht,fun hbs => ⟨b,hbs,hit⟩⟩

end DepthComparison

namespace V14Audit
open HFSplit Paper Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- (4) Choose the earlier domain once. Relativization and the certificate
run in parallel under this binder. Only the certificate searches for t and i. -/
def observingSentence (f : Form 2) (e : ℕ) (θ : Form 0) : Form 0 :=
  .ex (.conj θ.rel (DepthComparison.checkFormula f e))

theorem observingDepth (f : Form 2) (e : ℕ) (θ : Form 0) :
    (observingSentence f e θ).depth =
      max θ.depth (DepthComparison.checkFormula f e).depth + 1 := by
  rw [observingSentence,Form.depth,Form.depth,Form.depth_rel]

/-- Lemma 6. The outer sentence θ has no game-length restriction.
The cutoff in Lemma 10 will only constrain the oracle queries inside f. -/
theorem observe_spec {E f} (hf : Inspects E f) (hb : ∀ e i t, E e i t → e ≤ t/16)
    {e r} (hr : e + (2 + f.depth) ≤ r) {θ : Form 0} (hd : θ.depth ≤ r) :
    (observingSentence f e θ).depth ≤ r+1 ∧ ∀ s, 0 < s →
      ((observingSentence f e θ).holds s ↔
        ∃ t < s, ∃ i, 0 < i ∧ i ≤ t ∧ θ.holds i ∧ E e i t) := by
  obtain ⟨_,hdepth,cert⟩ := DepthComparison.certificate hf hb e
  constructor
  · rw [observingDepth]; omega
  intro s hs
  constructor
  · rintro ⟨U,hU,hθ,hcheck⟩
    obtain ⟨t,ht,i,hi,hit,rfl,hE⟩ := (cert s hs U hU).mp hcheck
    exact ⟨t,ht,i,hi,hit,(θ.sat_rel (a := []) rfl (by omega : i < s)).mp hθ,hE⟩
  · rintro ⟨t,ht,i,hi,hit,hθ,hE⟩
    have his : i < s := by omega
    exact ⟨domain i,domain_lt his,(θ.sat_rel (a := []) rfl his).mpr hθ,
      (cert s hs _ (domain_lt his)).mpr ⟨t,ht,i,hi,hit,rfl,hE⟩⟩

/-- The existential formulation used in both applications. The formula
itself and its semantics are given by observingSentence and observe_spec. -/
theorem lemma6 {E f} (hf : Inspects E f) (hb : ∀ e i t, E e i t → e ≤ t/16) :
    OneMore E (2 + f.depth) := by
  intro e r hr θ hd
  exact ⟨observingSentence f e θ,observe_spec hf hb hr hd⟩

/-- For Lemma 7 the witness is a fixed tuple. P is a sufficient height,
and locality transfers its truth across oracles agreeing below that height.
The concrete instance `semantic` below discharges both requirements. -/
structure Matrix (W : Type) where
  P : ℕ → W → ℕ
  eval : Oracle → ℕ → W → Prop
  input : ∀ e w, e < P e w
  locality : ∀ e w h, P e w ≤ h → ∀ A B, Agree h A B → (eval A e w ↔ eval B e w)

variable {W : Type} (M : Matrix W)
/-- (2), without i. Read this at every t, including the initial false stages.
Only the parameters e,w have to fit. The chosen position may equal t. -/
def works (e t : ℕ) (w : W) :=
  64 ≤ t ∧ M.P e w ≤ t/16 ∧ M.eval (stage t) e w
def J (e t : ℕ) := ∃ w, works M e t w
def drop (e t : ℕ) := J M e t ∧ ¬J M e (t+1)
def change (e t : ℕ) := ¬ (J M e t ↔ J M e (t+1))
def Detect (c : ℕ) := OneMore (fun e _ t => J M e t) c

variable {M} {c e d t : ℕ}
theorem fromInspection {f} (hf : Inspects (fun e _ t => J M e t) f) :
    Detect M (2 + f.depth) :=
  lemma6 hf fun e _ _ ⟨w,_,hw,_⟩ => ((M.input e w).trans_le hw).le


end
end V14Audit

namespace V14Audit
open HFSplit Classical
noncomputable section

def semantic {n} (p : BF (n+1)) : Matrix (Fin n → ℕ) where
  P := height
  eval A e w := p.sat (fun _ => True) A (env e w)
  input e w := by
    have hs := Nat.find_spec (height_exists e w) 0
    exact ord_mem.mp (show ord e < level (height e w) from hs)
  locality e w _ he _ _ hag := transfer p (height_iff.mp he) hag

theorem event_iff {n} (p : BF (n+1)) (e t) :
    J (semantic p) e t ↔ 64 ≤ t ∧ ∃ w : Fin n → ℕ, small e w (t/16) ∧
      p.sat (fun x => x < level (t/16)) (stage t) (env e w) := by
  constructor
  · rintro ⟨w,ht,hp,hw⟩
    have hs := height_iff.mp (show height e w ≤ t/16 from hp)
    exact ⟨ht,w,hs,(absolute p hs (A := stage t) (B := stage t)
      (fun _ _ _ _ => Iff.rfl)).mpr hw⟩
  · rintro ⟨ht,w,hs,hw⟩
    exact ⟨w,ht,height_iff.mpr hs,(absolute p hs (A := stage t) (B := stage t)
      (fun _ _ _ _ => Iff.rfl)).mp hw⟩


end
end V14Audit
