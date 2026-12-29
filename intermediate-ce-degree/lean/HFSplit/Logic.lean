module

public import HFSplit.Codes
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Why codes classify theories, and how to name a type (Lemma 4)

`Form k` has k available variables. The most recent binder has index zero.
`sat N a` uses membership on the first N natural codes, so `holds i` evaluates
a sentence on V_(2i). A bounded quantifier contributes one to `depth` too.

For the forward implication of `typ_iff`, equal codes give equal atomic
diagrams (extend a shorter play to a leaf) and matching responses in both
directions. Induct on the formula in `Form.agree`. For the converse, the
characteristic sentence `scott` itself distinguishes unequal root codes.
`describe` demands a witness for each child code and excludes every point
outside their disjunction. This accounts for the single increase in depth.
For a target with an arbitrary binary relation see `V14Audit.lemma4_arbitrary`.
-/
/-! First-order semantics, finite conjunctions, and characteristic formulas.
Variables are de Bruijn indices. The last quantifier binds index zero. -/
namespace HFSplit

inductive Form : ℕ → Type where
  | bot {k} : Form k
  | eq {k} (i j : Fin k) : Form k
  | mem {k} (i j : Fin k) : Form k
  | neg {k} (p : Form k) : Form k
  | conj {k} (p q : Form k) : Form k
  | ex {k} (p : Form (k+1)) : Form k

namespace Form
variable {k : ℕ}

def depth {k : ℕ} (f : Form k) : ℕ := match f with
  | bot | eq .. | mem .. => 0
  | neg p => p.depth
  | conj p q => max p.depth q.depth
  | ex p => p.depth + 1

def sat {k : ℕ} (N : ℕ) (a : Env) (f : Form k) : Prop := match f with
  | bot => False
  | eq i j => a.getD i 0 = a.getD j 0
  | mem i j => (a.getD j 0).testBit (a.getD i 0) = true
  | neg p => ¬p.sat N a
  | conj p q => p.sat N a ∧ q.sat N a
  | ex p => ∃ x < N, p.sat N (x::a)

def holds (p : Form 0) (n : ℕ) := p.sat (size n) []

def allOf (p : ℕ → Form k) : ℕ → Form k
  | 0 => neg bot
  | n+1 => conj (allOf p n) (p n)

theorem sat_allOf (p : ℕ → Form k) (N a n) :
    (allOf p n).sat N a ↔ ∀ i < n, (p i).sat N a := by
  induction n with
  | zero => simp [allOf,sat]
  | succ n ih => simp [allOf,sat,ih,Nat.forall_lt_succ_right]

theorem depth_allOf {p : ℕ → Form k} {n d} (h : ∀ i < n, (p i).depth ≤ d) :
    (allOf p n).depth ≤ d := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    exact max_le (ih fun i hi => h i (by omega)) (h n (by omega))

end Form

def Atomic (k : ℕ) (a b : Env) : Prop :=
  ∀ i j : Fin k, (a.getD i 0 = a.getD j 0 ↔ b.getD i 0 = b.getD j 0) ∧
    (a.getD j 0).testBit (a.getD i 0) = (b.getD j 0).testBit (b.getD i 0)

theorem code_zero {k N M} {a b : Env} (ha : a.length = k) (hb : b.length = k) :
    code N 0 a = code M 0 b ↔ Atomic k a b := by
  rw [code, code, ha, hb, pack_eq]
  constructor
  · intro h i j
    have hp : Nat.pair i j < k^2 := (Nat.pair_lt_max_add_one_sq _ _).trans_le
      (Nat.pow_le_pow_left (by omega) _)
    have h₁ := h (2 * Nat.pair i j) (by omega)
    have h₂ := h (2 * Nat.pair i j + 1) (by omega)
    have hd : (2 * Nat.pair i j + 1) / 2 = Nat.pair i j := by omega
    simp [atom,hd] at h₁ h₂
    exact ⟨h₁,h₂⟩
  · intro h z hz
    let i := (z/2).unpair.1
    let j := (z/2).unpair.2
    have hp : max i j ^ 2 + min i j ≤ z/2 := by
      simpa [i,j] using Nat.max_sq_add_min_le_pair i j
    have hk : max i j < k := by
      by_contra! e
      have := Nat.pow_le_pow_left e 2
      omega
    obtain ⟨h₁,h₂⟩ := h ⟨i,by omega⟩ ⟨j,by omega⟩
    unfold atom
    split
    · exact decide_eq_decide.mpr h₁
    · exact h₂

theorem code_atomic {k N M r} {a b : Env} (ha : a.length = k) (hb : b.length = k)
    (hn : 0 < N) (h : code N r a = code M r b) : Atomic k a b := by
  induction r generalizing k a b with
  | zero => exact (code_zero ha hb).mp h
  | succ r ih =>
    obtain ⟨y,_,he⟩ := ((code_step (ha.trans hb.symm)).mp h).1 0 hn
    intro i j
    simpa using ih (k := k+1) (by simp [ha]) (by simp [hb]) he i.succ j.succ

theorem Form.agree {N M k r} {a b : Env} (p : Form k)
    (ha : a.length = k) (hb : b.length = k) (hn : 0 < N)
    (h : code N r a = code M r b) (hd : p.depth ≤ r) :
    p.sat N a ↔ p.sat M b := by
  induction p generalizing a b r with
  | bot => rfl
  | eq i j => exact (code_atomic ha hb hn h i j).1
  | mem i j => simp only [sat,(code_atomic ha hb hn h i j).2]
  | neg p ih => exact not_congr (ih ha hb h hd)
  | conj p q ih jh =>
    exact and_congr (ih ha hb h (le_trans (le_max_left ..) hd))
      (jh ha hb h (le_trans (le_max_right ..) hd))
  | ex p ih =>
    cases r with
    | zero => simp [depth] at hd
    | succ r =>
      have hd' := Nat.le_of_succ_le_succ hd
      obtain ⟨f,g⟩ := (code_step (ha.trans hb.symm)).mp h
      constructor
      · rintro ⟨x,hx,hp⟩
        obtain ⟨y,hy,he⟩ := f x hx
        exact ⟨y,hy,(ih (by simp [ha]) (by simp [hb]) he hd').mp hp⟩
      · rintro ⟨y,hy,hp⟩
        obtain ⟨x,hx,he⟩ := g y hy
        exact ⟨x,hx,(ih (by simp [ha]) (by simp [hb]) he hd').mpr hp⟩

namespace Form
variable {k : ℕ}

def literal (p : Form k) (v : Bool) : Form k := if v then p else neg p

def diagram (k : ℕ) (a : Env) : Form k :=
  allOf (fun i => allOf (fun j =>
    if h : i < k ∧ j < k then
      let x : Fin k := ⟨i,h.1⟩
      let y : Fin k := ⟨j,h.2⟩
      conj (literal (eq x y) (decide (a.getD i 0 = a.getD j 0)))
        (literal (mem x y) ((a.getD j 0).testBit (a.getD i 0)))
    else bot) k) k

theorem sat_literal (p : Form k) (v : Bool) (M b) :
    (literal p v).sat M b ↔ (v = true ↔ p.sat M b) := by
  cases v <;> simp [literal,sat]

theorem sat_diagram (k : ℕ) (a b : Env) (M) :
    (diagram k a).sat M b ↔ Atomic k a b := by
  simp only [diagram,sat_allOf]
  constructor
  · intro h i j
    have hh := h i i.isLt j j.isLt
    simp only [i.isLt,j.isLt,and_self,dite_true,sat,sat_literal,decide_eq_true_eq] at hh
    exact ⟨hh.1,Bool.eq_iff_iff.mpr hh.2⟩
  · intro h i hi j hj
    obtain ⟨h₁,h₂⟩ := h ⟨i,hi⟩ ⟨j,hj⟩
    simp only [hi,hj,and_self,dite_true,sat,sat_literal,decide_eq_true_eq]
    exact ⟨h₁,Bool.eq_iff_iff.mp h₂⟩

/-- A conjunction indexed by the set of realized extension codes. -/
def everyCode (cs : List ℕ) (f : ℕ → Form k) :=
  allOf (fun i => f (cs.getD i 0)) cs.length

theorem all_indices (cs : List ℕ) (P : ℕ → Prop) :
    (∀ i < cs.length, P (cs.getD i 0)) ↔ ∀ c ∈ cs, P c := by
  constructor
  · intro h c hc
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
    simpa only [List.getD_eq_getElem _ _ hi] using h i hi
  · intro h i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)

/-- Each set bit occurs exactly once, in increasing order. -/
def extensions (r k c : ℕ) := (List.range (bound (k+1) r)).filter c.testBit

theorem extensions_nodup (r k c) : (extensions r k c).Nodup :=
  List.nodup_range.filter _

theorem all_extensions {a : Env} {k : ℕ} (ha : a.length = k) (N r) (P : ℕ → Prop) :
    (∀ c ∈ extensions r k (code N (r+1) a), P c) ↔
      ∀ x < N, P (code N r (x::a)) := by
  have hc (c) : c ∈ extensions r k (code N (r+1) a) ↔
      ∃ x < N, code N r (x::a) = c := by
    rw [extensions,List.mem_filter,List.mem_range,code,ha]
    constructor
    · rintro ⟨h,hc⟩
      simpa only [bit_pack h,List.contains_iff_mem,List.mem_map,List.mem_range] using hc
    · rintro ⟨x,hx,rfl⟩
      have h := code_lt N r (x::a)
      simp only [List.length_cons,ha] at h
      exact ⟨h,by rw [bit_pack h,List.contains_iff_mem];exact List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩⟩
  exact ⟨fun h x hx => h _ ((hc _).mpr ⟨x,hx,rfl⟩),fun h c hh => by
    obtain ⟨x,hx,rfl⟩ := (hc c).mp hh;exact h x hx⟩

def codeDiagram (k c : ℕ) : Form k :=
  allOf (fun i => allOf (fun j =>
    if h : i < k ∧ j < k then
      let x : Fin k := ⟨i,h.1⟩
      let y : Fin k := ⟨j,h.2⟩
      conj (literal (eq x y) (c.testBit (2*Nat.pair i j)))
        (literal (mem x y) (c.testBit (2*Nat.pair i j+1)))
    else bot) k) k

theorem leaf {k} {a : Env} (ha : a.length = k) (N) :
    codeDiagram k (code N 0 a) = diagram k a := by
  unfold codeDiagram diagram
  apply congrArg (fun f => allOf f k);funext i
  apply congrArg (fun f => allOf f k);funext j
  by_cases h : i < k ∧ j < k
  · have hp : Nat.pair i j < k^2 := (Nat.pair_lt_max_add_one_sq _ _).trans_le
      (Nat.pow_le_pow_left (by omega) _)
    have hd : (2 * Nat.pair i j + 1) / 2 = Nat.pair i j := by omega
    simp only [dite_eq_left h, code,ha]
    rw [bit_pack (by omega),bit_pack (by omega)]
    simp [atom,hd]
  · simp [h]

/-- The Scott--Hintikka formula depends only on the code. In particular a
    realized extension type contributes one child, whatever its multiplicity. -/
def describe : (r k : ℕ) → ℕ → Form k
  | 0,k,c => codeDiagram k c
  | r+1,k,c =>
    let cs := extensions r k c
    conj (everyCode cs (fun z => ex (describe r (k+1) z)))
      (neg (ex (everyCode cs (fun z => neg (describe r (k+1) z)))))

def scott (N r k : ℕ) (a : Env) : Form k := describe r k (code N r a)

theorem depth_describe (r k c) : (describe r k c).depth ≤ r := by
  induction r generalizing k c with
  | zero =>
    simp only [describe,codeDiagram]
    apply depth_allOf
    intro i hi
    apply depth_allOf
    intro j hj
    simp [hi,hj,depth,literal,apply_ite Form.depth]
  | succ r ih =>
    simp only [describe,depth,everyCode]
    apply max_le
    · apply depth_allOf;intro x _
      exact Nat.succ_le_succ (ih _ _)
    · apply Nat.succ_le_succ;apply depth_allOf;intro x _
      exact ih _ _

theorem depth_scott (N r k a) : (scott N r k a).depth ≤ r := depth_describe ..

theorem sat_codes {cs : List ℕ} {p : ℕ → Form k} {M a} :
    (everyCode cs p).sat M a ↔ ∀ c ∈ cs, (p c).sat M a :=
  (sat_allOf ..).trans (all_indices cs fun c => (p c).sat M a)

theorem sat_scott {N M r k} {a b : Env} (ha : a.length = k) (hb : b.length = k) :
    (scott N r k a).sat M b ↔ code N r a = code M r b := by
  unfold scott
  induction r generalizing a b k with
  | zero => rw [describe,leaf ha,sat_diagram,code_zero ha hb]
  | succ r ih =>
    have hh (x y : ℕ) := ih (k := k+1) (a := x::a) (b := y::b)
      (by simp [ha]) (by simp [hb])
    rw [describe]
    simp only [sat,sat_codes,all_extensions ha,hh,code_step (ha.trans hb.symm)]
    push Not
    rfl

end Form

def Same (r n m : ℕ) := ∀ p : Form 0, p.depth ≤ r → (p.holds n ↔ p.holds m)

theorem size_pos {n : ℕ} (hn : 0 < n) : 0 < size n :=
  level_strict (show 0 < 2*n by omega)

theorem typ_iff {r n m : ℕ} (hn : 0 < n) : typ r n = typ r m ↔ Same r n m := by
  constructor
  · intro h p hd
    exact p.agree rfl rfl (size_pos hn) h hd
  · intro h
    exact (Form.sat_scott rfl rfl).mp ((h _ (Form.depth_scott (size n) r 0 [])).mp
      ((Form.sat_scott rfl rfl).mpr rfl))

theorem restrict {r d n m} (hn : 0 < n) (hr : r ≤ d) (h : typ d n = typ d m) :
    typ r n = typ r m :=
  (typ_iff hn).mpr fun p hp => (typ_iff hn).mp h p (hp.trans hr)

end HFSplit
