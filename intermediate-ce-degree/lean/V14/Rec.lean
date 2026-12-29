module

public import V14.Sigma

@[expose] public section

/-!
# Representing primitive recursive graphs in HF

The Kuratowski pair `kp` allows a finite relation to be a set of pairs.
For primitive recursion store the entire finite computation in one such
relation. Check the initial value and the successor clause, and require
unambiguous reads. Induction recovers the correct value. Conversely,
`finite_image` packages the actual run and its auxiliary witnesses.
This establishes `graph` for the numerical operations used by the evaluator.
-/
namespace HF14
open V14Audit HFSplit Classical List.Vector
noncomputable section
set_option maxHeartbeats 3000000
variable {W : Type} {C : Ctx W} {x y z : W → ℕ}
def duo (x y : ℕ) := 2^x ||| 2^y
def kp (x y : ℕ) := duo (duo x x) (duo x y)
theorem duo_bit {x y z} : B (duo x y) z ↔ x = z ∨ y = z := by
  simp [B,duo,Nat.testBit_two_pow]
theorem kp_inj {a b c d} (h : kp a b = kp c d) : a = c ∧ b = d := by
  have hh (x) : duo a a = x ∨ duo a b = x ↔ duo c c = x ∨ duo c d = x := by
    rw [← duo_bit,← duo_bit];exact Iff.of_eq (congrArg (fun u => B u x) h)
  have aux {i j k l} (he : duo i j = duo k l) (u) : i = u ∨ j = u ↔ k = u ∨ l = u := by
    rw [← duo_bit,← duo_bit,he]
  have ha := (hh _).mp (.inl rfl)
  have hb := (hh _).mp (.inr rfl)
  have hd := (hh _).mpr (.inr rfl)
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hd with hd|hd <;>
    have := aux ha c <;> have := aux hb b <;> have := aux hd d <;> grind
theorem V.duoEq (hx : V C x) (hy : V C y) (hz : V C z) :
    D C fun w => z w = duo (x w) (y w) := by
  have h : D C fun w => B (z w) (x w) ∧ B (z w) (y w) ∧
      ∀ u, B (z w) u → x w = u ∨ y w = u := by
    apply D.and (hz.bit hx);apply D.and (hz.bit hy);apply D.all hz
    exact (hx.up.eq V.last).or (hy.up.eq V.last)
  apply h.iff;intro w
  constructor
  · rintro ⟨a,b,h'⟩
    apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr
    change _ ↔ B (duo (x w) (y w)) i
    rw [duo_bit]
    exact ⟨h' i,by rintro (rfl|rfl);exact a;exact b⟩
  · intro he;rw [he];simp [duo_bit]
theorem V.kpEq (hx : V C x) (hy : V C y) (hz : V C z) :
    D C fun w => z w = kp (x w) (y w) := by
  have h : D C fun w => ∃ u, B (z w) u ∧ ∃ v, B (z w) v ∧
      u = duo (x w) (x w) ∧ v = duo (x w) (y w) ∧ z w = duo u v := by
    apply D.ex hz;apply D.ex hz.up
    exact (hx.up.up.duoEq hx.up.up V.last.up).and
      ((hx.up.up.duoEq hy.up.up V.last).and (V.last.up.duoEq V.last hz.up.up))
  apply h.iff;intro w
  constructor
  · rintro ⟨u,_,v,_,rfl,rfl,h'⟩; exact h'
  · intro he;rw [he];exact ⟨_,duo_bit.mpr (.inl rfl),_,duo_bit.mpr (.inr rfl),rfl,rfl,rfl⟩

def Read (r i v : ℕ) := B r (kp i v) ∧ ∀ z, B r (kp i z) → z = v
theorem V.record (hr : V C z) (hx : V C x) (hy : V C y) :
    D C fun w => Read (z w) (x w) (y w) := by
  have h : D C fun w => (∃ p, B (z w) p ∧ p = kp (x w) (y w)) ∧
      ∀ p, B (z w) p → ∀ a, B p a → ∀ b, B a b → p = kp (x w) b → b = y w := by
    apply D.and
    · apply D.ex hr;exact hx.up.kpEq hy.up V.last
    apply D.all hr; apply D.all V.last; apply D.all V.last
    exact (hx.up.up.up.kpEq V.last V.last.up.up).imp (V.last.eq hy.up.up.up)
  apply h.iff;intro w
  constructor
  · rintro ⟨⟨_,hp,rfl⟩,hh⟩
    exact ⟨hp,fun b hb => hh _ hb _ (duo_bit.mpr (.inr rfl)) b (duo_bit.mpr (.inr rfl)) rfl⟩
  · exact fun h' => ⟨⟨_,h'.1,rfl⟩,by rintro _ hp _ _ b _ rfl;exact h'.2 b hp⟩

theorem finite_image (n : ℕ) (f : ℕ → ℕ) :
    ∃ r, ∀ p, B r p ↔ ∃ i < n, p = f i := by
  induction n with
  | zero => exact ⟨0,by simp [B]⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨r ||| 2 ^ f n,fun p => ?_⟩
    simp only [B,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      Nat.exists_lt_succ_right]
    exact or_congr (hr p) eq_comm

theorem trace (n) (f : ℕ → ℕ) :
    ∃ r, ∀ i ≤ n, Read r (ord i) (ord (f i)) := by
  obtain ⟨r,hr⟩ := finite_image (n+1) fun i => kp (ord i) (ord (f i))
  refine ⟨r,fun i hi => ⟨(hr _).mpr ⟨i,by omega,rfl⟩,?_⟩⟩
  intro v hv
  obtain ⟨j,_,he⟩ := (hr _).mp hv
  obtain ⟨h,rfl⟩ := kp_inj he
  rw [ord_strict.injective h]

theorem Num.eq (h : Num C x) (k : Num C y) : D C fun w => x w = y w :=
  (h.obj.eq k.obj).iff fun _ => ord_strict.injective.eq_iff
theorem Num.succ (h : Num C x) (k : Num C y) : D C fun w => y w = x w + 1 :=
  (h.obj.next k.obj).iff fun _ => next_iff.trans ord_strict.injective.eq_iff
theorem Num.zero (h : Num C x) : D C fun w => x w = 0 :=
  h.obj.empty.iff fun _ => ord_strict.injective.eq_iff (b := 0)

theorem S.vec {n} {P : W → (Fin n → ℕ) → Prop}
    (H : ∀ {U : Type} (A : Ctx U) (a : U → W) (v : U → Fin n → ℕ),
      (∀ f, Num C f → Num A fun u => f (a u)) →
      (∀ i, Num A fun u => v u i) → S A fun u => P (a u) (v u)) :
    S C fun w => ∃ v, P w v := by
  induction n generalizing W with
  | zero =>
    apply (H C id (fun _ => Fin.elim0) (fun _ h => h) (fun i => i.elim0)).iff
    intro w;exact ⟨fun h => ⟨_,h⟩,by rintro ⟨v,h⟩;rwa [Subsingleton.elim v Fin.elim0] at h⟩
  | succ n ih =>
    have hh : S C fun w => ∃ x, ∃ v : Fin n → ℕ, P w (Fin.cons x v) := by
      apply S.en;apply ih
      intro U A a v up hv
      apply H A (fun u => (a u).1) (fun u => Fin.cons (a u).2 (v u))
      · exact fun _ h => up _ h.up
      · intro i;cases i using Fin.cases with
        | zero => exact up _ Num.last
        | succ i => simpa using hv i
    apply hh.iff;intro w
    constructor
    · rintro ⟨x,v,h⟩;exact ⟨_,h⟩
    · rintro ⟨v,h⟩;exact ⟨v 0,fun i => v i.succ,by convert h;funext i;cases i using Fin.cases <;> rfl⟩

def Graph {n} (f : List.Vector ℕ n → ℕ) :=
  ∀ {U : Type} {A : Ctx U} {v : U → List.Vector ℕ n} {y : U → ℕ},
    (∀ i, Num A fun w => (v w).get i) → Num A y → S A fun w => y w = f (v w)

def RecOK (n v : ℕ) (a : ℕ) (g : ℕ → ℕ → ℕ) :=
  ∃ r, (∃ i, i = 0 ∧ ∃ b, b = a ∧ Read r (ord i) (ord b)) ∧
   (∀ i < n, ∃ j, j = i+1 ∧ ∃ b, Read r (ord i) (ord b) ∧
      ∃ c, c = g i b ∧ Read r (ord j) (ord c)) ∧ Read r (ord n) (ord v)

theorem rec_iff (n v a g) : RecOK n v a g ↔ v = n.rec a g := by
  let f (i : ℕ) : ℕ := i.rec a g
  constructor
  · rintro ⟨r,⟨_,rfl,_,rfl,h0⟩,hs,hv⟩
    have aux (i) (hi : i ≤ n) : Read r (ord i) (ord (f i)) := by
      induction i with
      | zero => exact h0
      | succ i ih =>
        obtain ⟨_,rfl,b,hb,_,rfl,hc⟩ := hs i hi
        have he := ord_strict.injective ((ih (by omega)).2 _ hb.1)
        subst b; exact hc
    exact ord_strict.injective ((aux n le_rfl).2 _ hv.1)
  · rintro rfl
    obtain ⟨r,hr⟩ := trace n f
    exact ⟨r,⟨0,rfl,a,rfl,hr 0 (by omega)⟩,
      fun i hi => ⟨_,rfl,_,hr i hi.le,_,rfl,hr _ hi⟩,hr _ le_rfl⟩

theorem graph {n} {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) : Graph f := by
  induction h with
  | zero => exact fun _ hy => hy.zero.s
  | succ =>
    intro U A v y hv hy
    exact ((show Num A (fun w => (v w).head) by simpa using hv 0).succ hy).s
  | get i => exact fun hv hy => (hy.eq (hv i)).s
  | @comp m n f g _ _ ih jh =>
    intro U A v y hv hy
    have hh : S A fun w => ∃ b : Fin n → ℕ, (∀ i, b i = g i (v w)) ∧ y w = f (ofFn b) := by
      apply S.vec
      intro T L a b up hb
      apply S.and
      · have aux (s : Finset (Fin n)) : S L fun u => ∀ i ∈ s, b u i = g i (v (a u)) := by
          induction s using Finset.induction_on with
          | empty => exact (Num.eq (up _ hy) (up _ hy)).s.iff fun _ => by simp
          | insert i s _ hi =>
            exact ((jh i (v := fun u => v (a u)) (fun j => up _ (hv j)) (hb i)).and hi).iff
              fun _ => by simp
        exact (aux Finset.univ).iff fun _ => by simp
      · apply ih _ (up _ hy)
        intro i;simpa using hb i
    apply hh.iff; intro w
    exact ⟨by rintro ⟨b,hb,he⟩;rw [funext hb] at he;exact he,fun he => ⟨_,fun _ => rfl,he⟩⟩
  | @prec n f g _ _ ih jh =>
    intro U A v y hv hy
    have hn : Num A (fun w => (v w).head) := by simpa using hv 0
    have ht (i : Fin n) : Num A (fun w => (v w).tail.get i) := by simpa using hv i.succ
    suffices S A (fun w => RecOK (v w).head (y w) (f (v w).tail)
        (fun i b => g (i ::ᵥ b ::ᵥ (v w).tail))) from this.iff fun _ => rec_iff .. 
    unfold RecOK
    apply S.ex;apply S.and
    · apply S.en;apply S.and Num.last.zero.s;apply S.en;apply S.and
      · apply ih _ Num.last;intro i;exact (ht i).up.up.up
      · exact (V.last.up.up.record Num.last.obj.up Num.last.obj).s
    apply S.and
    · apply S.all hn.up;apply S.en;apply S.and (Num.last.up.succ Num.last).s
      apply S.en;apply S.and (V.last.up.up.up.record Num.last.obj.up.up Num.last.obj).s
      apply S.en;apply S.and
      · apply jh _ Num.last
        intro i; cases i using Fin.cases with
        | zero => simpa using (show Num A.obj.num.num.num.num (fun w => w.1.1.1.2) from Num.last.up.up.up)
        | succ i => cases i using Fin.cases with
          | zero => simp only [get_cons_succ,get_cons_zero];exact Num.last.up
          | succ i => simp only [get_cons_succ];exact (ht i).up.up.up.up.up
      · exact (V.last.up.up.up.up.record Num.last.obj.up.up Num.last.obj).s
    · exact (V.last.record hn.obj.up hy.obj.up).s
end
end HF14
