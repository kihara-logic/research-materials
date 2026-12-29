module
public import HFSplit.Prediction
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace NK
open HFSplit Primrec
noncomputable section
open Classical
set_option maxHeartbeats 2000000

/-!
# Section 6. Machine conventions
A word is its rank starting at zero in length-lexicographic order.
Write p+1 in binary and delete its leading one. In particular there are
exactly 2^n−1 words shorter than n. We encode a natural by its rank itself.
A machine graph is given by a primitive recursive verification relation
with an existential time/certificate. It must be functional and its domain
must be prefix-free. All subsequent results work for any optimal machine.
-/
def len (p : ℕ) := Nat.log 2 (p+1)
theorem len_lo (p) : 2^len p ≤ p+1 := Nat.pow_log_le_self _ (by omega)
theorem len_hi (p) : p+1 < 2^(len p+1) := Nat.lt_pow_succ_log_self (by decide) _
theorem len_lt {p n} : len p < n ↔ p+1 < 2^n := by
  rw [← not_le, len,Nat.le_log_iff_pow_le (by decide) (by omega),not_le]
theorem prLen : Primrec len := by
  have h : PrimrecPred fun p : ℕ × ℕ => 2^p.2 ≤ p.1+1 :=
    nat_le.comp (prPow.comp snd) (succ.comp fst)
  apply (nat_findGreatest (p := fun x i => 2^i ≤ x+1) (succ.comp (.id : Primrec (fun x : ℕ => x))) h).of_eq
  intro p
  have hb : len p ≤ p+1 := (Nat.lt_two_pow_self (n := len p)).le.trans (len_lo p)
  exact le_antisymm ((Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : p+1 ≠ 0)).mpr
    (Nat.findGreatest_spec (P := fun i => 2^i ≤ p+1) hb (len_lo p))) (Nat.le_findGreatest (P := fun i => 2^i ≤ p+1) hb (len_lo p))

-- Arithmetic prefix test. Dropping the trailing length difference
-- restores the leading one together with the entire shorter word.
def Pref (p r : ℕ) := len p ≤ len r ∧ (r+1)/2^(len r-len p) = p+1
structure Machine where
  test : ℕ → ℕ → ℕ → Prop
  pr : PrimrecPred fun w : ℕ × ℕ × ℕ => test w.1 w.2.1 w.2.2
  unique : ∀ {p y t z u}, test p y t → test p z u → y = z
  pf : ∀ {p y t r z u}, test p y t → test r z u → Pref p r → p = r

def Optimal (U : Machine) := ∀ M : Machine, ∃ c : ℕ, ∀ p y t, M.test p y t →
  ∃ r u, U.test r y u ∧ len r ≤ len p + c

-- A header of k zeroes followed by one, then the word p.
def header (k p : ℕ) := 2^(k+1+len p) + p
theorem header_len (k p) : len (header k p) = k+1+len p := by
  have h := (len_hi p).trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : len p+1 ≤ k+1+len p))
  unfold header len at *
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ _ (k+1+_)]
    omega
theorem header_pref {k j p r} (h : Pref (header k p) (header j r)) :
    k = j ∧ Pref p r := by
  unfold Pref at h
  rw [header_len,header_len] at h
  let d := j+1+len r-(k+1+len p)
  have e : 2^(j+1+len r) = 2^(k+1+len p)*2^d := by
    rw [← pow_add, Nat.add_sub_of_le h.1]
  have hh := h.2
  unfold header at hh
  rw [e,Nat.add_assoc,Nat.mul_comm _ (2^d),Nat.mul_add_div (Nat.two_pow_pos d)] at hh
  have he : (r+1)/2^d = p+1 := by omega
  have a : 2^(len p+d) ≤ r+1 := by
    rw [pow_add,← Nat.le_div_iff_mul_le (Nat.two_pow_pos d),he]
    exact len_lo _
  have b : r+1 < 2^(len p+d+1) := by
    rw [show len p+d+1=len p+1+d by omega,pow_add _ (len p+1),
      ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d),he]
    exact len_hi _
  have eq : len r = len p+d := Nat.log_eq_of_pow_le_of_lt_pow a b
  exact ⟨by unfold d at eq;omega,by omega,by rw [show len r-len p=d by omega];exact he⟩
-- Self-delimiting integer code 0^k 1 p, k = len p. The header
-- determines the payload length, so comparable codewords coincide.
def short (a : ℕ) := header (len a) a
theorem short_pf {a b} (h : Pref (short a) (short b)) : a = b := by
  obtain ⟨e,_,h'⟩ := header_pref h
  rw [e,Nat.sub_self,pow_zero,Nat.div_one] at h'
  omega
theorem short_inj {a b} (e : short a = short b) : a = b :=
  short_pf (by rw [e];simp [Pref])
theorem prShort : Primrec short :=
  nat_add.comp (prPow.comp (nat_add.comp (succ.comp prLen) prLen)) .id

/-- Compile a partial operation specified by a verifiable graph on integers.
Its input a costs 2 len(a)+1 bits. The certificate is not program data. -/
theorem describe {U : Machine} (hu : Optimal U) {f : ℕ → ℕ → ℕ}
    (hf : Primrec₂ f) {ok : ℕ → ℕ → Prop} (ho : PrimrecRel ok)
    (det : ∀ a t u, ok a t → ok a u → f a t = f a u) :
    ∃ c : ℕ, ∀ a t, ok a t → ∃ p u, U.test p (f a t) u ∧ len p ≤ 2*len a+1+c := by
  let M : Machine := {
    test := fun p y z => p = short z.unpair.1 ∧ ok z.unpair.1 z.unpair.2 ∧ y = f z.unpair.1 z.unpair.2
    pr := by
      have z : Primrec fun w : ℕ × ℕ × ℕ => w.2.2.unpair := unpair.comp (snd.comp snd)
      exact (Primrec.eq.comp fst (prShort.comp (fst.comp z))).and
        ((ho.comp (fst.comp z) (snd.comp z)).and
        (Primrec.eq.comp (fst.comp snd) (hf.comp (fst.comp z) (snd.comp z))))
    unique := by
      rintro p y t z u ⟨a,b,rfl⟩ ⟨d,e,rfl⟩
      have hh := short_inj (a.symm.trans d)
      rw [← hh] at e ⊢
      exact det _ _ _ b e
    pf := by
      rintro p y t r z u ⟨rfl,_⟩ ⟨rfl,_⟩ h
      exact congrArg short (short_pf h) }
  obtain ⟨c,h⟩ := hu M
  refine ⟨c,fun a t ht => ?_⟩
  have hh : M.test (short a) (f a t) (Nat.pair a t) := by simp [M,ht]
  obtain ⟨p,u,hp,hl⟩ := h _ _ _ hh
  exact ⟨p,u,hp,hl.trans (by rw [short,header_len];omega)⟩

theorem total {U} (h : Optimal U) (y) : ∃ n, ∃ p t, U.test p y t ∧ len p = n := by
  obtain ⟨_,hh⟩ := describe h (f := fun a _ => a) .left
    (ok := fun _ t => t=t) (Primrec.eq.comp snd snd) (by intros;rfl)
  obtain ⟨p,t,hp,_⟩ := hh y 0 rfl
  exact ⟨_,p,t,hp,rfl⟩
def complexity {U} (h : Optimal U) (y) := Nat.find (total h y)
theorem upper {U} (h : Optimal U) {p y t} (hp : U.test p y t) : complexity h y ≤ len p :=
  Nat.find_min' (total h y) ⟨p,t,hp,rfl⟩

-- pack counts from the low end. Reverse the indices so the first
-- characteristic bit (at query code zero) appears at the left.
def initial (A : ℕ → Prop) (m : ℕ) := 2^m-1 + pack (fun i => decide (A (m-1-i))) m
theorem initial_len (A m) : len (initial A m) = m := by
  unfold initial len
  have := Nat.two_pow_pos m
  have := pack_lt (fun i => decide (A (m-1-i))) m
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ];omega

def Trivial {U} (h : Optimal U) (A : ℕ → Prop) :=
  ∃ c : ℕ, ∀ m, complexity h (initial A m) ≤ complexity h m + c


-- Apply a fixed partial decoder to the output of a shortest description.
-- Pair the original output and both verification certificates, keeping
-- exactly the old input, hence a subset of a prefix-free domain.
theorem transform {U} (h : Optimal U) {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f)
    {ok : ℕ → ℕ → Prop} (ho : PrimrecRel ok)
    (det : ∀ a t u, ok a t → ok a u → f a t = f a u) :
    ∃ c, ∀ a t, ok a t → complexity h (f a t) ≤ complexity h a + c := by
  let M : Machine := {
    test := fun p y z => U.test p z.unpair.1 z.unpair.2.unpair.1 ∧
      ok z.unpair.1 z.unpair.2.unpair.2 ∧ y = f z.unpair.1 z.unpair.2.unpair.2
    pr := by
      have z : Primrec fun w : ℕ × ℕ × ℕ => w.2.2.unpair := unpair.comp (snd.comp snd)
      have t := unpair.comp (snd.comp z)
      exact (U.pr.comp (Primrec.pair fst (Primrec.pair (fst.comp z) (fst.comp t)))).and
        ((ho.comp (fst.comp z) (snd.comp t)).and
        (Primrec.eq.comp (fst.comp snd) (hf.comp (fst.comp z) (snd.comp t))))
    unique := by
      rintro p y t z u ⟨a,b,rfl⟩ ⟨d,e,rfl⟩
      have hh := U.unique a d
      rw [← hh] at e ⊢
      exact det _ _ _ b e
    pf := fun a b => U.pf a.1 b.1 }
  obtain ⟨c,hc⟩ := h M
  refine ⟨c,fun a t ht => ?_⟩
  obtain ⟨p,u,hp,eq⟩ := Nat.find_spec (total h a)
  have hh : M.test p (f a t) (Nat.pair a (Nat.pair u t)) := by simp [M,hp,ht]
  obtain ⟨r,v,hr,hl⟩ := hc _ _ _ hh
  exact (upper h hr).trans (by rw [eq] at hl;exact hl)

def least (P : ℕ → Prop) (b : ℕ) :=
  Nat.findGreatest (fun n => ¬ ∃ i < n, P i) b
theorem least_le {P : ℕ → Prop} {b i} (h : P i) : least P b ≤ i := by
  have hp : ¬ ∃ j < least P b, P j :=
    Nat.findGreatest_spec (P := fun n => ¬ ∃ j < n,P j) (Nat.zero_le b) (by simp)
  exact le_of_not_gt fun hi => hp ⟨_,hi,h⟩
theorem least_ok {P : ℕ → Prop} {b i} (hi : i < b) (h : P i) : P (least P b) := by
  by_contra hn
  have hh : ¬ ∃ j < least P b + 1, P j := by
    rintro ⟨j,hj,hp⟩
    have := least_le (b := b) hp
    exact hn (by rwa [show least P b = j by omega])
  exact (Nat.lt_irrefl (least P b)) (Nat.le_findGreatest (P := fun n => ¬ ∃ j < n,P j)
    (Nat.lt_of_le_of_lt (least_le h) hi) hh)
theorem prLeast {α : Type} [Primcodable α] {P : α → ℕ → Prop} {b : α → ℕ}
    (hb : Primrec b) (hp : PrimrecRel P) : Primrec fun a => least (P a) (b a) :=
  nat_findGreatest (p := fun a n => ¬ ∃ i < n,P a i) hb
    (prExists (p := fun w : α × ℕ => P w.1) snd (hp.comp (fst.comp fst) snd)).not

