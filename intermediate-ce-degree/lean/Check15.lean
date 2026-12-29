import V15
open NK HFSplit V14Audit
#print axioms NK.optimal
#print axioms NK.clockOptimal
#print axioms NK.invariant
#print axioms NK.lemma12
#print axioms V15.lemma12
#print axioms V15.number_spec
#print axioms V15.proposition13
#print axioms V15.theorem2
#print axioms V15.theorem2_diagonal

example : REPred paperSplit ∧ degree empty < degree paperSplit ∧
    degree paperSplit < degree Halt ∧ TruthTable (Jump paperSplit) Halt ∧
    ¬ NK.KTrivial paperSplit := V15.theorem2

example {U : Machine} (h : Optimal U) :
    ∃ c b : ℕ, ∀ q ≥ b, ∃ m, complexity h m ≤ 4*Nat.log 2 (number q + 1)+c ∧
      number q ≤ complexity h (NK.initial paperSplit m) + c :=
  (V15.proposition13 h).1

-- In particular the approximation works with literal time-bounded simulation.
example : ∃ c, ∃ pf : PrefixCode c, ∃ h : Optimal (clocked c pf),
    ∃ F b, Strings h F b := by
  obtain ⟨c,pf,h⟩ := clockOptimal
  exact ⟨c,pf,h,lemma12 h⟩

-- If there is no visible stage the string is empty, even at s = 0.
example (M : Machine) (p : BF 5) (q s) (hn : ∀ t, ¬seen p s q t) :
    len (Z M p q s) = 0 := by
  have e : last p q s = 0 := Classical.byContradiction fun h => hn _ (at_last h)
  rw [Z,e,(raw_free ..).1,zero]

example (M : Machine) (p : BF 5) (g : Graph M p) (q s i b)
    (hn : New q i) (ha : last p q s < i) : ¬(psi p q i b).holds s := by
  rw [psi_iff g hn,Z,(raw_free ..).1,index_iff hn]
  exact fun h => ha.not_ge h.1

example (n : ℕ) : ¬Trivial optimal paperSplit ∧
    ∃ m, complexity optimal m + n < complexity optimal (NK.initial paperSplit m) :=
  ⟨(V15.proposition13 optimal).2,excess (V15.proposition13 optimal).1 n⟩

#eval IO.println "PASS: v15 statements, clocked machine, missing stages, absent bits and excess."
