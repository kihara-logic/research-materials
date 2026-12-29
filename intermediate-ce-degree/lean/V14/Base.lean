module
public import V14.Changes
public import V14.Recurrence

@[expose] public section

/-!
# Shared results for the two applications of Lemma 6

This import preserves the original public interface. The mathematical
arguments now have separate source files, all in namespace V14Audit.

* Rows.lean gives Lemma 9 and the semantic argument for Lemma 10.
* Observation.lean gives (2)–(4) and Lemma 6 for a specified inspection formula.
* Preservation.lean applies it to the last new type, giving (5)–(6) and Lemma 7.
* Changes.lean proves (8), both directions of convergence and the parity step.
* Recurrence.lean applies it to a recurrent type, giving Proposition 11.

The concrete inspection formulas are assembled in Test.lean. The actual
jump and agreement tests enter in Records.lean and Main.lean respectively.
-/


