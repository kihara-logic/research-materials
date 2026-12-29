module
public import V14.Core
public import V14.Depth

/- The cardinal version of Proposition 11 and the finite graph version of (7). -/
@[expose] public section

/-!
# Changing representations without changing the answers

* `proposition11_paper` restates the obstruction for partial predictors
  using the cardinal of a set of theories and infinitely many occurrences.
* `same_constant` packages Lemmas 6 and 7. Omitting an index is significant
  since assigning even an unused slot imposes a height test (`unused_slot`).
* `halt_to_diag` compiles oracle-free halting into ordinary diagonal halting.
  `tt_post` changes every question in advance, leaving the answer procedure intact.
* For (7) start with `cell` and `agrees`. The set σ contains coded
  (triple,bit) pairs. `checks_sparse` reads both positive and negative
  answers. `recordConjuncts` produces the two bounded formulas and
  `records_matrix` combines them. Records.lean specializes this construction
  to halting. The variants for initial segments and for arbitrary c.e.
  record conditions are also available as separate statements.
-/
open HFSplit V14Audit Classical
namespace V14Comparison
noncomputable section
set_option maxHeartbeats 1200000

theorem proposition11_paper {g : ℕ × ℕ →. ℕ} (hg : Partrec g)
    (correct : ∀ q n v, 0 < q → 0 < n → v ∈ g (q,n) → (refSet q n).card = v) :
    ∃ b, ∀ q ≥ b, ∀ n, 0 < n →
      {s | 0 < s ∧ theory (2*q) n = theory (2*q) s}.Infinite → ¬(g (q,n)).Dom := by
  obtain ⟨b,hb⟩ := proposition11_partial hg (fun q n v hq hn hv =>
    (exact_iff q n v).mpr (correct q n v hq hn hv))
  exact ⟨b,fun q hq n hn hr => hb q hq n hn ((recurrent_iff hn _).mpr hr)⟩

/-- One and the same constant in both lemmas, including the ordering of w and u. -/
theorem same_constant : ∃ L : Library, ∀ n (p : BF (n+1)),
    Detect (semantic p) (L.c1 p) ∧
    ∀ e d t, e + L.c1 p ≤ d → (∃ l, d = 2*l+1) → J (semantic p) e t →
      ∃ w, works (semantic p) e t w ∧
        ∀ u ≥ t, types d t = types d u → works (semantic p) e u w := by
  obtain ⟨L⟩ := library
  exact ⟨L,fun _ p => ⟨L.lemma6a p,fun _ _ _ => lemma7 (L.lemma6a p)⟩⟩

/-- Adding an unused index slot still subjects it to the height restriction. -/
theorem unused_slot :
    J (semantic (n := 0) (.eq 0 0)) 0 64 ∧ ¬ J2 (n := 0) (.eq 0 0) 0 64 64 := by
  constructor
  · rw [event_iff]
    refine ⟨le_rfl,Fin.elim0,?_,?_⟩
    · intro j
      have h : j = 0 := Fin.ext (by omega)
      rw [h]
      exact ord_lt (by decide : 0 < 64/16)
    · exact Eq.refl _
  · intro h
    have hh := ((event2_iff _ _ _ _).mp h).2.2.1
    omega

open HF14 in
theorem separated_equation7 :
    ∃ ρ κ : BF 3, freeOfOracle ρ ∧
      (∀ e σ A, Runs e σ ↔ ∃ b, ρ.sat (fun _ => True) A ![ord e,σ,b]) ∧
      (∀ e σ b A, κ.sat (fun _ => True) A ![ord e,σ,b] ↔ Checks A σ) ∧
      (∀ A e, Jump A e ↔ ∃ σ b,
        (BF.conj ρ κ).sat (fun _ => True) A ![ord e,σ,b]) := by
  obtain ⟨p,hp⟩ := sigma1_HF runs_re
  have hy : V raw (fun w => w.2.1) := ⟨(1 : Fin 3),fun _ _ => rfl⟩
  obtain ⟨κ,hκ⟩ := D.checks hy
  have he (e σ A) : Runs e σ ↔ ∃ b, p.erase.sat (fun _ => True) A ![ord e,σ,b] :=
    (hp e σ empty).trans (exists_congr fun b => (p.erased _ A).symm)
  have hc (e σ b A) : (κ : BF 3).sat (fun _ => True) A ![ord e,σ,b] ↔ Checks A σ :=
    hκ (e,σ,A) b
  refine ⟨p.erase,κ,erase_free _,he,hc,fun A e => ?_⟩
  rw [finite_jump]
  apply exists_congr
  intro σ
  rw [he e σ A]
  constructor
  · rintro ⟨⟨b,hb⟩,h⟩
    exact ⟨b,hb,(hc e σ b A).mpr h⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨⟨b,hb⟩,(hc e σ b A).mp h⟩

theorem off_pattern :
    ([false,true].findIdx (!·)) % 2 ≠ (([false,true].filter id).length % 2) := by decide

open Nat.Partrec Nat.Partrec.Code
/-- Diagonal halting with no oracle, using an ordinary natural input. -/
def diag (e : ℕ) := (eval (Denumerable.ofNat Code e) e).Dom

theorem diag_re : REPred diag :=
  (eval_part.comp (Computable.ofNat _) Computable.id).dom_re

open Primrec in
theorem halt_to_diag : ∃ f, Primrec f ∧ ∀ i, diag (f i) ↔ Halt i := by
  obtain ⟨c,hc⟩ := re_code halt_re
  let f (i : ℕ) := Encodable.encode (Code.comp c (Code.const i))
  refine ⟨f,Primrec.encode.comp (primrec₂_comp.comp (Primrec.const c)
    (primrec_const.comp .id)),fun i => ?_⟩
  have h : eval (Denumerable.ofNat Code (f i)) (f i) = eval c i := by
    simp [f,eval,eval_const,Bind.bind]
    exact Part.bind_some _ _
  rw [diag,h]
  exact hc i

open Primrec in
theorem tt_post {A C D : Oracle} (h : TruthTable A C) {r : ℕ → ℕ} (hr : Primrec r)
    (he : ∀ i, D (r i) ↔ C i) : TruthTable A D := by
  obtain ⟨qs,out,hq,ho,h⟩ := h
  refine ⟨fun i => (qs i).map r,out,list_map hq (hr.comp₂ .right),ho,fun i => ?_⟩
  have hb : bit D ∘ r = bit C := funext fun x => decide_eq_decide.mpr (he x)
  rw [List.map_map,hb]
  exact h i

theorem tt_diag {A} (h : REIn A refinement) : TruthTable A diag := by
  obtain ⟨f,hf,he⟩ := halt_to_diag
  exact tt_post (h.truthTable theorem2_sentences.2.2.2) hf he

theorem diag_degree : degree Halt = degree diag := by
  obtain ⟨f,hf,he⟩ := halt_to_diag
  have ht : TruthTable Halt diag := by
    open Primrec in
      exact ⟨fun x => [f x], fun p => p.2.getD 0 false,
        list_cons.comp hf (Primrec.const []),(list_getD false).comp snd (Primrec.const 0),
        fun x => show bit diag (f x) = bit Halt x from decide_eq_decide.mpr (he x)⟩
  apply le_antisymm
  · exact turing_iff.mp (Paper.tt_le ht)
  · exact turing_iff.mp (re_le_halt diag_re)

theorem alternate_theorem2 :
    REPred refinement ∧ degree empty < degree refinement ∧ degree refinement < degree diag ∧
      (∀ A, REIn A refinement → TruthTable A diag) := by
  obtain ⟨h1,h2,h3,_⟩ := theorem2_sentences
  exact ⟨h1,h2,diag_degree ▸ h3,fun _ h => tt_diag h⟩

end
end V14Comparison

namespace V14Comparison
open HF14
noncomputable section
set_option maxHeartbeats 1100000

/-- An entry for a positive triple (its number is i), with a Boolean value. -/
def cell (i : ℕ) (b : Bool) :=
  kp (kp (ord (Q i)) (kp (ord (N i)) (ord (K i)))) (ord b.toNat)

def wellFormed (σ : ℕ) := ∀ z, B σ z → ∃ i b, z = cell i b
def agrees (σ : ℕ) (A : Oracle) := ∀ i b, B σ (cell i b) → b = bit A i

/-- On any finite graph of bits, including sparse graphs, the inspection
    formula is exactly agreement, without any initial-segment requirement. -/
theorem checks_sparse {σ : ℕ} (hs : wellFormed σ) (A : Oracle) :
    Checks A σ ↔ agrees σ A := by
  have hv (i) (b : Bool) :
      (ord b.toNat ≠ 0 ↔ atomX A (ord (Q i)) (ord (N i)) (ord (K i))) ↔
      b = bit A i := by
    rw [ask_iff];cases b <;> by_cases ha : A i <;> simp [bit,ord,ha]
  constructor
  · intro h i b hz
    obtain ⟨q,n,k,v,he,ha⟩ := h _ hz
    obtain ⟨he',rfl⟩ := kp_inj he
    obtain ⟨rfl,he''⟩ := kp_inj he'
    obtain ⟨rfl,rfl⟩ := kp_inj he''
    exact (hv i b).mp ha
  · intro h z hz
    obtain ⟨i,b,rfl⟩ := hs z hz
    exact ⟨_,_,_,_,rfl,(hv i b).mpr (h i b hz)⟩

def fromRecords (R : ℕ × ℕ → Prop) (A : Oracle) (e : ℕ) :=
  ∃ σ, R (e,σ) ∧ agrees σ A

/-- Separate the two tests in (7). The witness b certifies R with no
oracle. Only κ reads A, on precisely the entries of σ, even if the graph
has gaps. Its truth is independent of e and b on a well-formed record. -/
theorem recordConjuncts {R : ℕ × ℕ → Prop} (hr : REPred R) :
    ∃ ρ κ : BF 3, freeOfOracle ρ ∧
      (∀ e σ A, R (e,σ) ↔ ∃ b, ρ.sat (fun _ => True) A ![ord e,σ,b]) ∧
      (∀ e σ b A, wellFormed σ → (κ.sat (fun _ => True) A ![ord e,σ,b] ↔ agrees σ A)) := by
  obtain ⟨p,hp⟩ := sigma1_HF hr
  have hy : V raw (fun w => w.2.1) := ⟨(1 : Fin 3),fun _ _ => rfl⟩
  obtain ⟨κ,hκ⟩ := D.checks hy
  have he (e σ A) : R (e,σ) ↔ ∃ b, p.erase.sat (fun _ => True) A ![ord e,σ,b] :=
    (hp e σ empty).trans (exists_congr fun b => (p.erased _ A).symm)
  have hc (e σ b A) : (κ : BF 3).sat (fun _ => True) A ![ord e,σ,b] ↔ Checks A σ :=
    hκ (e,σ,A) b
  exact ⟨p.erase,κ,erase_free _,he,fun e σ b A hw =>
    (hc e σ b A).trans (checks_sparse hw A)⟩

/-- Version of (7) for any oracle-free c.e. condition on finite records. -/
theorem records_matrix {R : ℕ × ℕ → Prop} (hr : REPred R)
    (hw : ∀ e σ, R (e,σ) → wellFormed σ) :
    ∃ ρ κ : BF 3, freeOfOracle ρ ∧ ∀ A e, fromRecords R A e ↔
      ∃ w : Fin 2 → ℕ, (BF.conj ρ κ).sat (fun _ => True) A (env e w) := by
  obtain ⟨ρ,κ,free,he,hc⟩ := recordConjuncts hr
  refine ⟨ρ,κ,free,fun A e => ?_⟩
  have pair (w : Fin 2 → ℕ) : env e w = ![ord e,w 0,w 1] := by
    funext i;fin_cases i <;> rfl
  constructor
  · rintro ⟨σ,hs,ha⟩
    obtain ⟨b,hb⟩ := (he e σ A).mp hs
    refine ⟨![σ,b],?_⟩
    rw [pair]
    exact ⟨hb,(hc e σ b A (hw _ _ hs)).mpr ha⟩
  · rintro ⟨w,h⟩
    rw [pair] at h
    have hs := (he e (w 0) A).mpr ⟨w 1,h.1⟩
    exact ⟨_,hs,(hc e _ _ A (hw _ _ hs)).mp h.2⟩

/- No renumbering of e is required for the quantitative estimate once
    halting is given as a c.e. relation on well-formed partial records. -/
open Paper in
theorem sparse_approximation_halt {R : ℕ × ℕ → Prop} (hr : REPred R)
    (hw : ∀ e σ, R (e,σ) → wellFormed σ) :
    (∃ p : BF 3, ∃ c, PrimrecRel (J (semantic (n := 2) p)) ∧
      Detect (semantic p) c ∧
      (∀ A e, fromRecords R A e ↔ ∃ w : Fin 2 → ℕ, p.sat (fun _ => True) A (env e w)) ∧
      (∀ e t, count (drop (semantic p) e) t ≤ g c e) ∧
      (∀ e t, count (change (semantic p) e) t ≤ limit c e) ∧
      (∀ e, ∃ b, ∀ t ≥ b, J (semantic p) e t ↔ fromRecords R Split e)) ∧
    TruthTable (fromRecords R Split) Halt := by
  obtain ⟨ρ,κ,_,hp⟩ := records_matrix hr hw
  let p : BF (2+1) := .conj ρ κ
  obtain ⟨L,common⟩ := same_constant
  have h6 := (common 2 p).1
  have hj (e) : fromRecords R Split e ↔ ∃ w, (semantic p).eval Split e w := hp Split e
  have conv (e) : ∃ b, ∀ t ≥ b, J (semantic p) e t ↔ fromRecords R Split e := by
    obtain ⟨b,hb⟩ := convergence h6 e
    exact ⟨b,fun t hu => (hb t hu).trans (hj e).symm⟩
  have bound := change_bound h6
  exact ⟨⟨p,L.c1 p,prJ p,h6,hp,injury_bound h6,bound,conv⟩,
    truthTableOfChanges (prJ p) bound conv⟩

open Paper in
theorem sparse_approximation {R : ℕ × ℕ → Prop} (hr : REPred R)
    (hw : ∀ e σ, R (e,σ) → wellFormed σ) :
    (∃ p : BF 3, ∃ c, PrimrecRel (J (semantic (n := 2) p)) ∧
      Detect (semantic p) c ∧
      (∀ A e, fromRecords R A e ↔ ∃ w : Fin 2 → ℕ, p.sat (fun _ => True) A (env e w)) ∧
      (∀ e t, count (drop (semantic p) e) t ≤ g c e) ∧
      (∀ e t, count (change (semantic p) e) t ≤ limit c e) ∧
      (∀ e, ∃ b, ∀ t ≥ b, J (semantic p) e t ↔ fromRecords R Split e)) ∧
    TruthTable (fromRecords R Split) diag := by
  obtain ⟨h,ht⟩ := sparse_approximation_halt hr hw
  obtain ⟨f,hf,he⟩ := halt_to_diag
  exact ⟨h,tt_post ht hf he⟩

end
end V14Comparison
