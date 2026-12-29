module

public import HFSplit.Codes

@[expose] public section

/-!
# One comparison algorithm for all depths

The recursion parameter of `prCode` is part of the input. A node carries the
remaining rounds, domain size and tuple. Generate its finite list of children,
evaluate them at smaller depth, then pack their set of values. This proves
uniform primitive recursiveness even for a variable depth. Use `prExists`
for a bounded search and `reExists` for an unbounded semidecision.
-/
/-! Uniform primitive recursiveness, including the variable-depth recursion. -/
namespace HFSplit
open Primrec

theorem prPow : Primrec (fun n : ℕ => 2^n : ℕ → ℕ) := by
  refine (nat_rec₁ (f := fun _ x => x*2) 1 (nat_mul.comp₂ .right (.const 2))).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]

theorem prTower : Primrec₂ tower :=
  nat_rec (α := ℕ) (g := fun _ p => 2 ^ p.2) .id (prPow.comp₂ (snd.comp₂ .right))

theorem prSize : Primrec size :=
  prTower.comp (const 0) (nat_mul.comp (const 2) .id)

theorem prBound : Primrec₂ bound := by
  unfold bound
  simp only [pow_two]
  exact prTower.comp₂ (nat_mul.comp₂ (.const 2) (nat_mul.comp₂ nat_add nat_add))
    (succ.comp₂ .right)

theorem prCap : Primrec cap := prBound.comp (const 0) .id

theorem prBit : Primrec₂ Nat.testBit := by
  have h : PrimrecPred fun p : ℕ × ℕ => p.1 / 2^p.2 % 2 = 1 :=
    Primrec.eq.comp (nat_mod.comp (nat_div.comp fst (prPow.comp snd)) (const 2)) (const 1)
  exact h.decide.of_eq fun _ => Nat.testBit_eq_decide_div_mod_eq.symm

theorem prAtom : Primrec₂ atom := by
  have h : Primrec (fun p : Env × ℕ => (p.2/2).unpair) :=
    unpair.comp (nat_div.comp snd (const 2))
  have i := (list_getD 0).comp (fst (β := ℕ)) (fst.comp h)
  have j := (list_getD 0).comp (fst (β := ℕ)) (snd.comp h)
  exact Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
    (Primrec.eq.comp i j).decide (prBit.comp j i)

theorem prPack {α : Type} [Primcodable α] {p : α → ℕ → Bool} {n : α → ℕ}
    (hp : Primrec₂ p) (hn : Primrec n) : Primrec fun x => pack (p x) (n x) := by
  have hb : Primrec Bool.toNat := dom_bool _
  exact nat_rec' (h := fun x z => 2^z.1 * (p x z.1).toNat + z.2) hn (const 0)
    (nat_add.comp₂ (nat_mul.comp₂ (prPow.comp₂ (fst.comp₂ .right))
      (hb.comp₂ (hp.comp₂ .left (fst.comp₂ .right)))) (snd.comp₂ .right))

theorem prContains : Primrec₂ (fun l : List ℕ => fun i => l.contains i) := by
  have H : PrimrecRel (fun l : List ℕ => fun i => i ∈ l) :=
    (Primrec.eq.exists_mem_list).of_eq fun _ => by simp
  exact (PrimrecPred.decide H).of_eq fun _ => by simp

private abbrev Node := ℕ × ℕ × Env
private def nextNodes (v : Node) : List Node :=
  if v.1 = 0 then [] else
    (List.range v.2.1).map fun x => (v.1-1, v.2.1, x::v.2.2)

private def collect (v : Node) (l : List ℕ) : Option ℕ :=
  some (if v.1 = 0 then pack (atom v.2.2) (2*v.2.2.length^2)
    else pack (fun i => l.contains i) (bound (v.2.2.length+1) (v.1-1)))

private theorem prNext : Primrec nextNodes := by
  unfold nextNodes
  refine Primrec.ite (Primrec.eq.comp fst (const 0)) (const []) ?_
  apply list_map (list_range.comp (fst.comp snd))
  exact Primrec.pair (nat_sub.comp (fst.comp fst) (const 1))
    (Primrec.pair (fst.comp (snd.comp fst)) (list_cons.comp snd (snd.comp (snd.comp fst))))

private theorem prCollect : Primrec₂ collect := by
  unfold Primrec₂ collect
  simp only [pow_two]
  have L : Primrec (fun p : Node × List ℕ => p.1.2.2.length) :=
    list_length.comp (snd.comp (snd.comp fst))
  refine option_some.comp (Primrec.ite (Primrec.eq.comp (fst.comp fst) (const 0)) ?_ ?_)
  · exact prPack (prAtom.comp₂ (snd.comp₂ (snd.comp₂ (fst.comp₂ .left))) .right)
      (nat_mul.comp (const 2) (nat_mul.comp L L))
  · exact prPack (prContains.comp₂ (snd.comp₂ .left) .right)
      (prBound.comp (succ.comp L) (nat_sub.comp (fst.comp fst) (const 1)))

theorem prCode : Primrec fun v : ℕ × ℕ × Env => code v.2.1 v.1 v.2.2 := by
  refine nat_omega_rec' _ fst prNext prCollect ?_ ?_
  · rintro ⟨r,N,a⟩ v hv
    cases r <;> simp [nextNodes] at hv
    obtain ⟨x,_,rfl⟩ := hv
    simp
  · rintro ⟨r,N,a⟩
    cases r <;> simp [nextNodes, collect, code, List.map_map, Function.comp_def]

theorem prTyp : Primrec₂ typ :=
  prCode.comp (Primrec.pair fst (Primrec.pair (prSize.comp snd) (const [])))

theorem prExists {α : Type} [Primcodable α] {p : α → ℕ → Prop} {n : α → ℕ}
    (hn : Primrec n) (hp : PrimrecRel p) : PrimrecPred fun x => ∃ i < n x, p x i := by
  have H : PrimrecRel (fun i x => p x i) := PrimrecPred.comp hp (Primrec.pair snd fst)
  exact (H.exists_mem_list.comp (list_range.comp hn) .id).of_eq fun _ => by simp

theorem reExists {α : Type} [Primcodable α] {p : α → ℕ → Prop}
    (hp : PrimrecRel p) : REPred fun x => ∃ i, p x i := by
  classical
  have H : Computable₂ fun x i => if p x i then some 0 else (none : Option ℕ) :=
    (Primrec.ite hp (const (some 0)) (const none)).to_comp
  exact (Partrec.rfindOpt H).dom_re.of_eq fun x => by
    rw [Nat.rfindOpt_dom]
    simp [Option.mem_def, ite_eq_iff]

end HFSplit
