module

public import V14.Oracle
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Building the witness test from three fixed formulas (Lemma 6)

The target universe V_(2s) has only membership. `Library` fixes a guard
for the time and position, a test for membership in V_H, and a formula
answering queries at time t. These are fixed before the bounded matrix δ.

1. (9) `ask_formula` packages `D.atom14`. `small_formula` uses H iterations
   of power set from the empty set and tests membership in the result.
2. (10) `compile` replaces each oracle atom by the query formula and bounds
   each quantifier by membership. `compiled` is an equivalence even inside
   negations. `verified` also checks the heights of all argument slots.
3. (11) `stageTest` places D,t,H,i and all n witness binders before
   the conjunction of the guard and the verified matrix. For the semantic
   proof, `stageTest_sat` factors the guard out of the witness block.
   `stageTest_spec` then applies `wrap_spec`. Depth.lean counts the binders
   on the original syntax, including their contribution to guard depth.

The guard requires the numeral 64. Its presence implies s ≥ 33, permitting
the table construction. For 33 ≤ s ≤ 64 the inequalities 64 ≤ t < s fail.
This covers every positive s. See Test.lean for the two argument conventions.
-/
namespace V14Audit
open HFSplit HFSplit.FO
set_option maxHeartbeats 1500000

/-- Stage test (11). The assignment after the four existential
    quantifiers is [i,H,t,D,e,U]. The 64 test is literal Num₆₄. -/
def lower (n : ℕ) : Form 6 :=
  .ex (.conj (.num n 6) (.neg (.conj (.neg (.eq 0 3)) (.neg (.mem 0 3)))))

theorem lower_spec (n s y h t d e u) :
    (lower n).sat (size s) [y,h,ord t,d,e,u] ↔ n < 2*s ∧ n ≤ t := by
  change (∃ z < size s, (Form.num n 6).sat _ (z :: _) ∧
    ¬(z ≠ ord t ∧ ¬ B (ord t) z)) ↔ _
  constructor
  · rintro ⟨z,hz,he,hb⟩
    obtain rfl := (Form.sat_num n 6 (size s) z [y,h,ord t,d,e,u] hz).mp he
    refine ⟨ord_mem.mp hz,le_of_not_gt fun ht => hb ⟨ord_strict.injective.ne ht.ne',?_⟩⟩
    intro ha
    obtain ⟨i,hi,hj⟩ := (bit_ord _ _).mp ha
    have := ord_strict.injective hj
    omega
  · rintro ⟨hz,ht⟩
    have z : ord n < size s := ord_lt hz
    refine ⟨_,z,(Form.sat_num _ _ _ _ _ z).mpr rfl,?_⟩
    rintro ⟨hn,hb⟩
    rcases ht.eq_or_lt with rfl|hlt
    · exact hn rfl
    · exact hb ((bit_ord _ _).mpr ⟨n,hlt,rfl⟩)

theorem lower_fits {s n y h x d e u}
    (hl : (lower n).sat (size s) [y,h,x,d,e,u]) : n < 2*s := by
  obtain ⟨z,hz,hnum,_⟩ := hl
  obtain rfl := (Form.sat_num n 6 (size s) z [y,h,x,d,e,u] hz).mp hnum
  exact ord_mem.mp hz

def Guard (f : Form 6) := ∀ s, 0 < s → ∀ e, ord e < size s → ∀ U < size s,
  ∀ d < size s, ∀ x < size s, ∀ h < size s, ∀ y < size s,
    f.sat (size s) [y,h,x,d,ord e,U] ↔
    ∃ t < s, ∃ i < s, x = ord t ∧ y = ord i ∧ d = domain t ∧ h = ord (t/16) ∧
      U = domain i ∧ 0 < i ∧ 64 ≤ t ∧ i ≤ t

theorem guard_formula : ∃ f, Guard f := by
  -- We can use the table formulas once the ordinal 64 exists. First
  -- build the two Earlier tests at every such s, then enforce 64 ≤ t.
  let A := inputs 33 le_rfl
  have hu : T A (fun w => w.2.2) :=
    T.var (i := (1 : Fin 2)) (fun _ hw => hw.2.2) (fun _ _ => rfl)
  have g : D A.new.new.new.new fun w => ∃ t < A.s w.1.1.1.1, ∃ i < A.s w.1.1.1.1,
      w.1.1.2 = ord t ∧ w.2 = ord i ∧ w.1.1.1.2 = domain t ∧ w.1.2 = ord (t/16) ∧
      w.1.1.1.1.2.2 = domain i ∧ 0 < i ∧ i ≤ t := by
    -- The four outer binders were for objects. Identify t and i as
    -- earlier indices by their ordinal codes, and D and U as their levels.
    apply D.past14;apply D.past14
    apply D.and (T.new.up.up.up.up.eq I.early.up.obj)
    apply D.and (T.new.up.up.eq I.early.obj)
    apply D.and (D.earlier14 I.early.up T.new.up.up.up.up.up)
    apply D.and (T.new.up.up.up.eq (I.early.up.floor14 (fun _ h => h.1.2)).obj)
    apply D.and (D.earlier14 I.early hu.up.up.up.up.up.up)
    exact (I.zero.lt I.early).and (I.early.le I.early.up)
  obtain ⟨f,hf⟩ := g
  refine ⟨.conj (lower 64) f,?_⟩
  intro s _ e he U hu' d hd x hx h hh y hy
  have spec (hs : 33 ≤ s) := hf (((((s,e,U),d),x),h),y) ⟨⟨⟨⟨⟨hs,he,hu'⟩,hd⟩,hx⟩,hh⟩,hy⟩
  constructor
  · rintro ⟨hl,hg⟩
    have hs : 33 ≤ s := by
      have := lower_fits (s := s) (n := 64) (y := y) (h := h) (x := x) (d := d)
        (e := ord e) (u := U) hl
      omega
    obtain ⟨t,ht,i,hi,rfl,h1,h2,h3,h4,h5,h6⟩ := (spec hs).mp hg
    exact ⟨t,ht,i,hi,rfl,h1,h2,h3,h4,h5,((lower_spec 64 s y h t d (ord e) U).mp hl).2,h6⟩
  · rintro ⟨t,ht,i,hi,rfl,h1,h2,h3,h4,h5,h6,h7⟩
    exact ⟨(lower_spec 64 s y h t d (ord e) U).mpr ⟨by omega,h6⟩,(spec (by omega)).mpr
      ⟨t,ht,i,hi,rfl,h1,h2,h3,h4,h5,h7⟩⟩

def start : Ctx (ℕ × ℕ) where
  k := 1
  s := Prod.fst
  a w := [ord w.2]
  ok w := 64 ≤ w.2 ∧ w.2 < w.1
  big _ h := (by decide : 33 ≤ 64).trans (h.1.trans h.2.le)
theorem startI : I start Prod.snd := by
  have h (w) (hw : start.ok w) : w.2 < lim (start.s w) := by
    change 64 ≤ w.2 ∧ w.2 < w.1 at hw;change _ < 2*w.1-2;omega
  exact ⟨T.var (i := (0 : Fin 1)) (fun w hw => ord_lt ((h w hw).trans_le (Nat.sub_le _ _)))
    (fun _ _ => rfl),h⟩

def SmallAt (f : Form 2) := ∀ s h, 33 ≤ s → h < s → ∀ u < size s,
    f.sat (size s) [u,ord h] ↔ u < level h
def AskAt (f : Form 4) := ∀ s t, 64 ≤ t → t < s → ∀ x y z,
    x < level (t/16) → y < level (t/16) → z < level (t/16) →
    (f.sat (size s) [x,y,z,ord t] ↔ atomX (stage t) x y z)

theorem small_formula : ∃ f, SmallAt f := by
  let C : Ctx (ℕ × ℕ) := {
    k := 1
    s := Prod.fst
    a := fun w => [ord w.2]
    ok := fun w => 33 ≤ w.1 ∧ w.2 < w.1
    big := fun _ h => h.1 }
  have hi : I C Prod.snd := by
    refine ⟨T.var (i := (0 : Fin 1)) (fun w hw => ord_lt ?_) (fun _ _ => rfl),?_⟩
    · change w.2 < 2*w.1;have : w.2 < w.1 := hw.2;omega
    · intro w hw;change w.2 < 2*w.1-2
      have : w.2 < w.1 := hw.2;have : 33 ≤ w.1 := hw.1;omega
  obtain ⟨f,hf⟩ := D.in14 (C := C.new) hi.up (fun _ hw => hw.1.2) T.new
  exact ⟨f,fun s h hs hh u hu => hf ((s,h),u) ⟨⟨hs,hh⟩,hu⟩⟩

theorem ask_formula : ∃ f, AskAt f := by
  let A := start.new.new.new
  let C := A.assume fun w => w.2 < level (w.1.1.1.2/16) ∧
    w.1.2 < level (w.1.1.1.2/16) ∧ w.1.1.2 < level (w.1.1.1.2/16)
  have h := D.atom14 (C := C) startI.up.up.up.weaken (fun _ h => h.1.1.1.1)
    ⟨T.new.weaken,fun _ h => h.2.1⟩ ⟨T.new.up.weaken,fun _ h => h.2.2.1⟩
    ⟨T.new.up.up.weaken,fun _ h => h.2.2.2⟩
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun s t ht hs x y z hx hy hz => ?_⟩
  have le : level (t/16) ≤ size s := level_strict.monotone (by omega : t/16 ≤ 2*s)
  exact hf ((((s,t),z),y),x)
    ⟨⟨⟨⟨⟨ht,hs⟩,hz.trans_le le⟩,hy.trans_le le⟩,hx.trans_le le⟩,hx,hy,hz⟩

structure Library where
  guard : Form 6
  check : Form 2
  ask : Form 4
  base : Guard guard
  tiny : SmallAt check
  answer : AskAt ask

theorem library : Nonempty Library := by
  obtain ⟨a,ha⟩ := guard_formula
  obtain ⟨b,hb⟩ := small_formula
  obtain ⟨c,hc⟩ := ask_formula
  exact ⟨⟨a,b,c,ha,hb,hc⟩⟩

namespace Library
variable (L : Library)
def compile (L : Library) {m k : ℕ} (p : BF m) (t : Fin k) (σ : Fin m → Fin k) : Form k :=
  match p with
  | .eq i j => .eq (σ i) (σ j)
  | .mem i j => .mem (σ i) (σ j)
  | .ask i j u => ren ![σ i,σ j,σ u,t] L.ask
  | .neg p => .neg (L.compile p t σ)
  | .conj p q => .conj (L.compile p t σ) (L.compile q t σ)
  | .exIn j p => .ex (.conj (.mem 0 (σ j).succ)
      (L.compile p t.succ (Fin.cases 0 fun i => (σ i).succ)))

theorem compiled {m k : ℕ} (p : BF m) {s t} (ht : 64 ≤ t) (hs : t < s)
    (b : Fin k) (σ : Fin m → Fin k) {a : Env} {v : Fin m → ℕ}
    (hb : a.getD b 0 = ord t) (hv : ∀ i, a.getD (σ i) 0 = v i)
    (h : ∀ i, v i < level (t/16)) :
    (L.compile p b σ).sat (size s) a ↔ p.sat (fun _ => True) (stage t) v := by
  induction p generalizing k a with
  | eq | mem => simp only [compile,Form.sat,BF.sat,hv]
  | neg _ ih => exact not_congr (ih _ _ hb hv h)
  | conj _ _ ih jh => exact and_congr (ih _ _ hb hv h) (jh _ _ hb hv h)
  | ask i j l =>
    refine Iff.trans ?_ (L.answer _ _ ht hs _ _ _ (h i) (h j) (h l))
    rw [compile];apply ren_sat
    intro u;fin_cases u
    · exact hv i
    · exact hv j
    · exact hv l
    · exact hb
  | exIn j p ih =>
    -- Membership in the old parameter forces u back into V_H. This is
    -- exactly the transitivity step needed to reuse (9) below a binder.
    simp only [compile,Form.sat,BF.sat,Fin.val_zero,Fin.val_succ,List.getD_cons_succ,
      List.getD_cons_zero,hv,true_and]
    apply exists_congr;intro u
    have le : level (t/16) ≤ size s := level_strict.monotone (by omega : t/16 ≤ 2*s)
    rw [and_iff_right_of_imp (fun hh => (mem_smaller hh.1).trans ((h j).trans_le le))]
    apply and_congr_right;intro hu
    apply ih
    · exact hb
    · intro i;cases i using Fin.cases with
      | zero => rfl
      | succ i => exact hv i
    · intro i;cases i using Fin.cases <;> simp [h,(mem_smaller hu).trans (h j)]

def verify {m k} (p : BF m) (b h : Fin k) (σ : Fin m → Fin k) : Form k :=
  .conj (.allOf (fun i => if hi : i < m then ren ![σ ⟨i,hi⟩,h] L.check else .bot) m)
    (L.compile p b σ)

theorem verified {m k} (p : BF m) {s t} (ht : 64 ≤ t) (hs : t < s)
    (b j : Fin k) (σ : Fin m → Fin k) {a : Env} {v : Fin m → ℕ}
    (hb : a.getD b 0 = ord t) (hj : a.getD j 0 = ord (t/16)) (hv : ∀ i, a.getD (σ i) 0 = v i)
    (h : ∀ i, v i < size s) :
    (L.verify p b j σ).sat (size s) a ↔
      (∀ i, v i < level (t/16)) ∧ p.sat (fun _ => True) (stage t) v := by
  simp only [verify,Form.sat,Form.sat_allOf]
  refine Iff.trans (and_congr ?_ Iff.rfl) (and_congr_right ?_)
  · have aux (i : Fin m) : (ren ![σ i,j] L.check).sat (size s) a ↔ v i < level (t/16) := by
      refine Iff.trans ?_ (L.tiny s (t/16) (by omega) (by omega) _ (h i))
      apply ren_sat; intro j;fin_cases j;exact hv i;exact hj
    constructor
    · intro hh i;have := hh i i.isLt;rw [dite_eq_left i.isLt] at this;exact (aux i).mp this
    · intro hh i hi;rw [dite_eq_left hi];exact (aux ⟨i,hi⟩).mpr (hh _)
  · exact fun h' => L.compiled p ht hs b σ hb hv h'

def close : (n : ℕ) → Form (n+4) → Form 4
  | 0,f => f
  | n+1,f => close n (.ex f)
theorem closed (n) (f : Form (n+4)) (M : ℕ) (v : Env) :
    (close n f).sat M v ↔ ∃ X : Fin n → ℕ, (∀ j, X j < M) ∧ f.sat M (List.ofFn X ++ v) := by
  induction n with
  | zero => simp [close]
  | succ n ih =>
    rw [close,ih];constructor
    · rintro ⟨X,hX,x,hx,hs⟩
      refine ⟨Fin.cons x X,?_,?_⟩
      · intro j;cases j using Fin.cases <;> simp [hx,hX]
      · simpa [List.ofFn_succ] using hs
    · rintro ⟨X,hX,hs⟩
      refine ⟨fun j => X j.succ,fun j => hX _,X 0,hX _,?_⟩
      simpa only [List.ofFn_succ,List.cons_append] using hs

def wrap (f : Form 4) : Form 2 :=
  .ex (.ex (.ex (.ex (.conj L.guard (ren ![4,0,2,1] f)))))
theorem wrap_spec {E : ℕ → ℕ → ℕ → Prop} {f : Form 4}
    (hf : ∀ s e i t, 64 ≤ t → t < s → ord e < size s → i ≤ t →
      (f.sat (size s) [ord e,ord i,ord t,ord (t/16)] ↔ E e i t))
    (he : ∀ e i t, E e i t → 64 ≤ t) : Inspects E (L.wrap f) := by
  intro s hs e hU U hu
  have hren (y h x d) : (ren (n := 6) ![4,0,2,1] f).sat (size s) [y,h,x,d,ord e,U] ↔
      f.sat (size s) [ord e,y,x,h] := by
    apply ren_sat;intro j;fin_cases j <;> rfl
  constructor
  · rintro ⟨d,hd,x,hx,h,hh,y,hy,hg',hf'⟩
    obtain ⟨t,ht,i,_,rfl,rfl,rfl,rfl,hu',hi,h0,h1⟩ :=
      (L.base s hs e hU U hu d hd x hx h hh y hy).mp hg'
    exact ⟨t,ht,i,hi,h1,hu',(hf _ _ _ _ h0 ht hU h1).mp ((hren _ _ _ _).mp hf')⟩
  · rintro ⟨t,ht,i,hi,hit,hu',hh⟩
    have h0 := he _ _ _ hh
    have hx : ord t < size s := ord_lt (by omega : t < 2*s)
    have hy : ord i < size s := ord_lt (by omega : i < 2*s)
    have hh' : ord (t/16) < size s := ord_lt (by omega : t/16 < 2*s)
    have hd := domain_lt ht
    exact ⟨_,hd,_,hx,_,hh',_,hy,(L.base s hs e hU U hu _ hd _ hx _ hh' _ hy).mpr
      ⟨t,ht,i,by omega,rfl,rfl,rfl,rfl,hu',hi,h0,hit⟩,
      (hren _ _ _ _).mpr ((hf s e i t h0 ht hU hit).mpr hh)⟩

/-- Push the guard into the witness block, shifting its free variables at every step. -/
def insertGuard {k : ℕ} : ℕ → Form k → Form k → Form k
  | n+1, g, .ex p => .ex (insertGuard n (ren Fin.succ g) p)
  | _, g, p => .conj g p

theorem insertGuard_sat {k} (n) (g p : Form k) (M a) :
    (insertGuard n g p).sat M a ↔ g.sat M a ∧ p.sat M a := by
  induction n generalizing k a with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p <;> try rfl
    rename_i f
    have aux (z) : (ren Fin.succ g).sat M (z::a) ↔ g.sat M a :=
      ren_sat Fin.succ g M (fun _ => List.getD_cons_succ)
    simp only [insertGuard,Form.sat,ih,aux]
    exact ⟨fun ⟨z,hz,h,hf⟩ => ⟨h,z,hz,hf⟩,fun ⟨h,z,hz,hf⟩ => ⟨z,hz,h,hf⟩⟩

/-- The actual formula (11). After choosing D,t,H,i the environment
is [i,H,t,D,e,U]. The renaming passes [e,i,t,H] to the witness test.
Each witness binder shifts the guard by one to prevent capture. -/
def stageTest (L : Library) (n) (f : Form (n+4)) : Form 2 :=
  .ex (.ex (.ex (.ex (insertGuard n L.guard (ren ![4,0,2,1] (close n f))))))

theorem stageTest_sat (L : Library) (n) (f : Form (n+4)) (M a) :
    (stageTest L n f).sat M a ↔ (L.wrap (close n f)).sat M a := by
  -- Keep the same D,t,H,i on both sides. The inner equivalence is
  -- valid for their entire environment, with no side conditions.
  simp only [stageTest,wrap,Form.sat]
  iterate 4 (apply exists_congr; intro; apply and_congr_right; intro)
  exact insertGuard_sat ..

/-- For the proof of (11), the guard is independent of all witnesses.
The argument applies also to a tuple of length zero. -/
theorem stageTest_spec {n} {E : ℕ → ℕ → ℕ → Prop} {f : Form (n+4)}
    (h : Inspects E (L.wrap (close n f))) : Inspects E (L.stageTest n f) := by
  intro s hs e he U hu
  exact (L.stageTest_sat n f _ _).trans (h s hs e he U hu)

end Library
end V14Audit
