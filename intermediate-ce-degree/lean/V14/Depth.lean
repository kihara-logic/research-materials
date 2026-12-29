module
public import V14.Test

@[expose] public section

/-!
# Computing the uniform constant for Lemma 6

Fix the depths g,b,a of the guard, height check and query formula.
Each bounded quantifier costs one, conjunction takes a maximum and an
oracle atom costs a. Hence the joint height and matrix check has depth
max(b,cost a δ). Take the maximum with g, bind n witnesses,
then bind D,t,H,i. Adding two gives c_δ. One unit
pays for binding the input and one covers the constant term in e+1.

`uniform_constants` fixes g,b,a before every matrix. In Proposition 11
this gives a threshold independent of the recurrent position. `early_sound`
also proves that a successful iteration cannot name the current universe.
-/
open HFSplit V14Audit
namespace DepthComparison
set_option maxHeartbeats 1000000

/-- Quantifier depth obtained by replacing each oracle atom by a formula
    of depth a. No free-variable renaming affects this computation. -/
def cost (a : ℕ) {m} : BF m → ℕ
  | .eq .. | .mem .. => 0
  | .ask .. => a
  | .neg p => cost a p
  | .conj p q => max (cost a p) (cost a q)
  | .exIn _ p => cost a p + 1

/-- Only three fixed natural numbers from the language implementation occur. -/
def constantFor (g b a n : ℕ) {m} (p : BF m) :=
  2 + (max g (max b (cost a p)) + n + 4)

theorem ren_depth {m k} (p : Form m) (σ : Fin m → Fin k) :
    (FO.ren σ p).depth = p.depth := by
  induction p generalizing k <;> simp_all [FO.ren,Form.depth]

theorem compile_depth (L : Library) {m k} (p : BF m) (t : Fin k) (σ : Fin m → Fin k) :
    (L.compile p t σ).depth = cost L.ask.depth p := by
  induction p generalizing k <;> simp_all [Library.compile,cost,Form.depth,ren_depth]

theorem all_depth {k} {f : ℕ → Form k} {m d : ℕ}
    (hm : 0 < m) (h : ∀ i < m, (f i).depth = d) : (Form.allOf f m).depth = d := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Form.allOf,Form.depth,h m (by omega)]
    cases m with
    | zero => simp [Form.allOf,Form.depth]
    | succ n => rw [ih (by omega) (fun i hi => h i (by omega)),max_self]

theorem verify_depth (L : Library) {m k} (p : BF m) (t h : Fin k) (σ : Fin m → Fin k)
    (hm : 0 < m) : (L.verify p t h σ).depth = max L.check.depth (cost L.ask.depth p) := by
  rw [Library.verify, Form.depth,compile_depth]
  apply congrArg (fun d => max d (cost L.ask.depth p))
  apply all_depth hm
  intro i hi
  simp [hi,ren_depth]

theorem close_depth (n : ℕ) (f : Form (n+4)) :
    (Library.close n f).depth = f.depth + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Library.close,ih,Form.depth];omega

theorem wrap_depth (L : Library) (f : Form 4) :
    (L.wrap f).depth = max L.guard.depth f.depth + 4 := by
  simp only [Library.wrap,Form.depth,ren_depth]

/-- Count the initial existential quantifiers so that the guard in (11)
is placed exactly beneath the n witness binders, including when n = 0. -/
def startsWithEx {k} : ℕ → Form k → Prop
  | 0, _ => True
  | n+1, .ex p => startsWithEx n p
  | _, _ => False

theorem close_startsWithEx (n b) (f : Form (n+4)) (h : startsWithEx b f) :
    startsWithEx (b+n) (Library.close n f) := by
  induction n generalizing b with
  | zero => exact h
  | succ n ih =>
    rw [Library.close, show b+(n+1)=b+1+n by omega]
    exact ih (b+1) (.ex f) h

theorem insertGuard_depth {k l} (n) (g : Form k) (σ : Fin l → Fin k) (p : Form l) (h : startsWithEx n p) :
    (Library.insertGuard n g (FO.ren σ p)).depth = max (g.depth+n) p.depth := by
  induction n generalizing k l with
  | zero =>
    rw [show Library.insertGuard 0 g (FO.ren σ p) = .conj g (FO.ren σ p) by cases FO.ren σ p <;> rfl,
      Form.depth,ren_depth,Nat.add_zero]
  | succ n ih =>
    cases p <;> simp only [startsWithEx] at h
    rename_i f
    rw [FO.ren,Library.insertGuard,Form.depth,ih _ _ _ h,ren_depth,Form.depth]
    omega

/-- The exact depth of (11), followed by the comparison with its
factored version. Moving n binders can cost as much as n in depth. -/
theorem stageTest_depth (L : Library) (n) (f : Form (n+4)) :
    (Library.stageTest L n f).depth = max L.guard.depth f.depth + n + 4 ∧
    (L.wrap (Library.close n f)).depth ≤ (Library.stageTest L n f).depth ∧
    (Library.stageTest L n f).depth ≤ (L.wrap (Library.close n f)).depth + n := by
  have h : startsWithEx n (Library.close n f) := by
    simpa using close_startsWithEx n 0 f (by cases f <;> trivial)
  simp only [Library.stageTest,Form.depth,insertGuard_depth _ _ _ _ h,wrap_depth,close_depth]
  omega

theorem c1_depth (L : Library) {n} (p : BF (n+1)) :
    L.c1 p = constantFor L.guard.depth L.check.depth L.ask.depth n p := by
  rw [Library.c1,Library.test1,(stageTest_depth ..).1,verify_depth _ _ _ _ _ (by omega)]
  rfl

theorem c2_depth (L : Library) {n} (p : BF (n+2)) :
    L.c2 p = constantFor L.guard.depth L.check.depth L.ask.depth n p := by
  rw [Library.c2,Library.test2,(stageTest_depth ..).1,verify_depth _ _ _ _ _ (by omega)]
  rfl

theorem uniform_constants : ∃ g b a : ℕ,
    (∀ n (p : BF (n+1)), Detect (semantic p) (constantFor g b a n p)) ∧
    (∀ n (p : BF (n+2)), OneMore (J2 p) (constantFor g b a n p)) := by
  obtain ⟨L⟩ := library
  refine ⟨L.guard.depth,L.check.depth,L.ask.depth,?_,?_⟩
  · intro n p; rw [← c1_depth]; exact L.lemma6a p
  · intro n p; rw [← c2_depth]; exact L.lemma6b p

open HFSplit.FO

/-- Semantic soundness of the two-power iteration even for small universes
    and for unrestricted indices. No assertion of surjectivity there. -/
theorem early_sound {s j U} (hs : 0 < s) (h : Iter14 (rep Power 2) s j U) :
    j < s ∧ U = domain j := by
  obtain ⟨R,_,h0,step,rfl⟩ := h
  have hb (i) : get s R i < size s := by
    have ht : get s R i < level (lim s + 1) := pack_lt _ _
    exact ht.trans_le (level_strict.monotone (by unfold lim;omega : lim s+1 ≤ 2*s))
  have hm : Monotone dom := by
    intro i k hik
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (level_strict.monotone hik)) _
  have run (i) (hi : i ≤ j) : get s R i = dom (2*i) := by
    induction i with
    | zero => simpa [dom,level_zero] using h0
    | succ i ih =>
      have he := ih (by omega)
      have hp := step i hi
      rw [he] at hp
      rw [Nat.mul_succ]
      exact (rep_iff hm power_iff (he ▸ hb i : dom (2*i) < size s) (hb _)).mp hp
  have eq := run j le_rfl
  have lt := dom_lt.mp (eq ▸ hb j : dom (2*j) < level (2*s))
  exact ⟨by omega,eq⟩

end DepthComparison
