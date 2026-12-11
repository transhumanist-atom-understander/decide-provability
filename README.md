# decide-provability

Priest-style labelled tableaux for sentences with witness comparisons: those of Guaspari and
Solovay's R⁻, the logic of Rosser sentences, which is GL (Gödel–Löb provability logic) with
`□A ≺ □B` and `□A ≼ □B`. The tableaux are those of Priest's *An Introduction to Non-Classical
Logic* §1.4 and §2.4, with the rule for `¬□` that makes them GL tableaux and rules for the
comparisons. A box can be that of one of [several systems](#several-systems), `□₁A` and `□₂A`,
with nothing assumed of how they stand to each other, and a comparison is then of two boxed
formulas of whatever systems. It is a Lean library, `RTableau`, that the Python package `rtableau` of
[wrap-provability](https://github.com/transhumanist-atom-understander/wrap-provability) uses;
use it from there. It depends on nothing but Lean and the
[Lean REPL](https://github.com/augustepoiroux/repl), so it builds in half a minute, the library
and the REPL that the wrapper runs:

    $ lake build

The rules for comparisons are complete for R⁻, [as set out below](#why-they-are-complete): a
tableau closes if its sentence is a theorem of R⁻ and doesn't if it is not, and then each open
branch describes a countermodel. For a sentence of GL, one with no comparison, the rules that
apply are GL's, so its tableau closes if it is a theorem of GL and doesn't if it is not.

The wrapper runs that REPL in this project, with `RTableau` imported once, and has it evaluate
Lean. `#eval Tableau.decide A` prints the tableau for the sentence `A` as a Lean file, defining
it as `t`, or fails with `A`'s parse error: a sentence letter is any run of characters other
than whitespace, parentheses and the connectives, `¬ □ ◇ ⊡` bind tightest, then `≺` and `≼`,
then `∧`, `∨`, `→`, `↔`, each associating to the right, `⊤` is read as `¬⊥` and `⊡A` as
`A ∧ □A`. What `≺` and `≼` compare must be written as boxed formulas: `□p ≺ □q ∧ r` is
`(□p ≺ □q) ∧ r`, and `¬□p ≺ □q` doesn't parse, but `¬(□p ≺ □q)` does. Subscript digits straight
after `□`, `◇` or `⊡` are the number of its [system](#several-systems): `□₁p`, `◇₂p`, `⊡₁₂p`.
Those straight after `≺` or `≼` are the system of the two boxes it compares, which are written
with it or with none, so `□p ≺₁ □q` is `□₁p ≺ □₁q`, and `□₂p ≺₁ □q` doesn't parse. A sentence
letter can have subscript digits in it, as `C₁` does, but not right after a box: `□₁p` is not
the box of a letter `₁p`.

`Tableau.decide` takes a second argument, what to print of the tableau in place of the file.
`#eval Tableau.decide A (·.tex)` prints the tableau as a `prooftree` of the `prooftrees` LaTeX
package, with its sentence letters as they are. `#eval Tableau.decide A ("\n".intercalate ·.modelsTex)` prints the
models that the open branches describe, from left to right and one for branches that describe
the same, each as a tree of the `forest` LaTeX package, for a document that also has the package
`amssymb` and the TikZ library `shapes.multipart`, with a blank line between them, or nothing if
the tableau closed; with `·.modelsLean` in place of `·.modelsTex`, each as a Lean term, a
[model](#models) that Lean reads again, on lines of its own. A model is drawn with its worlds as a tree, an arrow from each to the worlds just below
it, which stands for the transitive order that generates, and by each world what holds there:
its sentence letters, and the order in which the boxed formulas that first hold there are
witnessed. The boxed formulas are named `b₁`, `b₂` and so on there and spelled out below the
worlds, to keep the drawing narrow. An arrow to a world of a numbered
[system](#several-systems) has the number by it. Each is a countermodel.

`#eval Tableau.satisfied A m` prints whether the sentence `A` holds in the model `m`, a Lean
term, and builds no tableau: `#eval Tableau.satisfied "□p → p" {}` prints `false`, so `□p → p`
is not a theorem. `#eval Tableau.model m (·.tex)` prints `m` as that tree of `forest`, and
`#eval Tableau.model m` as the Lean term again. Each fails with what is wrong with `m`, if
it has a letter that no sentence has, or something in an order that is not a boxed formula.

A sentence letter is printed as it is, in LaTeX too, so one that is LaTeX is as LaTeX has it:
`\varphi`, or `p_{1}`. What the LaTeX is for `φ` is not for this library to know. The wrapper
knows, and asks for two things. `#eval Tableau.letters A` prints the sentence letters of `A`,
each once, with a space between them. `#eval Tableau.decide A (·.format fun t s => t.tex s)`
prints the `prooftree` as a Python format string: the place of each letter among those, `{0}`
for the first, where the letter would be, and the braces that are LaTeX's doubled. The wrapper
turns each letter into LaTeX and formats the string with them. `fun t s => t.modelsTex s` and
the like take the place of `fun t s => t.tex s`: `s` is how to spell the connectives and the
letters, a `Formula.Style`. `#eval Tableau.sentenceTex A` prints such a format string for the
sentence alone, and builds no tableau for it. `#eval Tableau.model m (·.format)` prints the
letters of the model `m`, with a space between them, and on the lines after that such a format
string for its tree.

The REPL is required at the tag for this project's toolchain, so the two move together, and is
built here as the executable `repl`, with the library linked in. The REPL interprets the Lean it
is given, and its own executable interprets a library that is imported too; this one runs what
is evaluated of `RTableau` as compiled code, which builds a tableau some fifteen times faster.
It is the library it was linked with that it runs, so `lake build` after a change to it.

The tableau is built each time, for each thing that is printed of it, and nothing is kept: for
a sentence of a line, that takes a tenth of a millisecond, where the REPL takes a few
milliseconds to evaluate anything at all. The Lean file is a record of the tableau, which
`#eval IO.print t.tex` and the like can be added to, but Lean builds a tableau much faster than
it reads the file of one: it takes far longer to elaborate the definition of `t` than to work
out what it defines. So there is nothing to gain by keeping the file to read again.

A tableau can be too large to build, and `Tableau.decide` takes the time it has for one, in
milliseconds: `#eval Tableau.decide A (·.tex) (ms := 1000)` fails with `out of time` if the
tableau is not built and printed within a second. Nothing stops a calculation in Lean from
outside it, short of killing the REPL, so this one asks the clock as it goes: the procedure at
each step, and what prints a tableau or takes the models from it at each node. It gives up
where it is when its time has passed, and the REPL has replied a few hundredths of a second
after that, about one for each second the tableau was being built, and is there for the next
request. Asking costs nothing that shows in the time a tableau takes.

    $ lake exe repl
    {"cmd": "import RTableau"}

    {"env": 0}

    {"cmd": "#eval Tableau.decide \"□(□⊤ ≺ □⊥)\"", "env": 0}

    {"messages": [{"severity": "info", "data": "import RTableau\n\n/-- □(□¬⊥ ≺ □⊥) is a theorem of R⁻ -/\ndef t : Tableau where ..."}], "env": 1}

The file says what its tableau shows: that the sentence is a theorem of R⁻, or of GL if it has
no comparison; or that it is not a theorem of R⁻, or of GL. Where its boxes are of more than
one system, it says CS for GL, and R⁻ over CS for R⁻.

## The tableau

The tableau starts from `¬A, 0` and applies Priest's rules for `¬¬`, `∧`, `∨`, `→`, `↔` and
their negations, with these modal rules:

    □A, i   irj  ⟹  A, j
    ¬□A, i       ⟹  irj,  ¬A, j,  □A, j     j new
    ◇A, i        ⟹  irj,  A, j,  □¬A, j     j new
    ¬◇A, i       ⟹  □¬A, i
    irj   jrk    ⟹  irk

The rule for `¬□` is Priest's rule for `◇¬`, with the `□A, j` that makes it GL's, so Löb's
theorem goes through, and the rule for `◇` likewise. Transitivity is Priest's rule for K4.
The branch closes on `A, i` and `¬A, i`, or on `⊥, i`.

An implication between boxed formulas, `□A → □B, i`, is not split where the branch has settled
it: where `□B` is on the branch at `i` or at a world that sees `i`, or `¬□A` at `i` or at a
world `i` sees, or `A` is `B`. That changes the tableau and not what it shows: an implication
the branch has settled is true in the model an open branch describes.

Each line is expanded once; a rule with two premises is applied to each, which looks for the
other, so whichever comes second finds the first. Lines are expanded in order of appearance,
except that rules that don't branch go before the rules for `¬□` and `◇`, which start a new
world, and those before rules that branch. Branching rules add their lines even when they are
already there; the other rules only add lines that are new.

With boxes of [several systems](#several-systems), a world sees another for a system, `irₐj`,
and the rules are those, for each system, with one in place of transitivity:

    □ₐA, i   irₐj  ⟹  A, j
    ¬□ₐA, i        ⟹  irₐj,  ¬A, j,  □ₐA, j     j new
    irᵦj   jrₐk    ⟹  irₐk

## Several systems

`□₁A` says that `A` is provable in system 1, `□₂A` that it is in system 2, and so on for any
number; `□A`, with none, is the box of a system of its own, system 0, so `□₀A` is `□A`. The
systems are as in Critch's *Modal Fixpoint Cooperation without Löb's Theorem*, where each of
three agents has its own proof system extending Peano Arithmetic, `□_A`, `□_B` and `□_C`: here
they are numbered. Nothing is assumed of how they stand to each other, so `□₁p → □₂p` is not a
theorem, nor `□₁⊥ → □₂⊥`. What is assumed is what holds of any systems that extend arithmetic:
each box is a box of GL, and what one system proves, every system proves that it proves,

    □ₐA → □ᵦ□ₐA

since that `A` is provable in a system is a true Σ₁ sentence, and each system proves those.
That logic is CS, of Carlson and Smoryński, as Artemov and Beklemishev's *Provability logic*
(Handbook of Philosophical Logic, vol. 13, §8.1) has it for two boxes: it holds of any two
systems, and by a theorem of Smoryński's there are two of which nothing more holds.

A sentence that all of the systems prove is one that each proves that all prove, by that axiom,
so the conjunction `□₁A ∧ □₂A ∧ □₃A` is a box of GL too, with Löb's theorem: it is Critch's
`□_E`, and no connective is needed for it. His theorem is that three agents each of whom
cooperates if its own system proves that everyone cooperates if all three systems prove that
everyone does, all cooperate. With `E` for `A ∧ B ∧ C` and `T` for `□₁E ∧ □₂E ∧ □₃E → E`, the
tableau closes for

    H ∧ □₁H ∧ □₂H ∧ □₃H → E      where H is (□₁T → A) ∧ (□₂T → B) ∧ (□₃T → C)

and doesn't close without `□₃H`: what the agents are has to be provable in each system, and
the model it gives then has one world below the first, for system 3.

### The models

A model is a finite tree, as a model of GL is, each of whose worlds, but the first, is of one
system: the worlds above see it for that system and for no other. So `□ₐA` holds at a world if
`A` holds at every world below it that is of system `a`. A boxed formula that holds at a world
still holds at every world below, of whatever system, which is the axiom above, and it is
witnessed at the world where it first holds. These are Carlson's models of CS, a model of GL
with a set of worlds for each box, taken as trees with the sets disjoint; the logic is complete
for his (Artemov and Beklemishev, Theorem 108), and the rules here are sound for those and
complete for these, so it is complete for these too.

The rule in place of transitivity is what that says of the tableau: `k` is of system `a`, since
`j` sees it for `a`, so `i`, above `j`, sees it for `a` as well, whatever system `j` is of.
With `b` the same as `a` it is transitivity. The worlds of a branch then form such a tree: a
world is of the system that the rule for `¬□ₐ` or `◇ₐ` started it for, and every world above
sees it for that one. The rule for `¬□ₐA` adds `□ₐA` to the new world, as GL's does, and a
branch on which a world of system `a` below it has `¬A` again closes, so a branch ends.

### Comparisons of two systems

A comparison is of two boxed formulas, of the same system or of two: `□₁A ≺ □₂B` says that
`□₁A` is witnessed before `□₂B` is, in arithmetic that system 1 has a proof of `A` smaller than
any proof that system 2 has of `B`. The boxed formulas of all the systems that hold at a world
are in one order there, as those of one system are, so the [rules for
comparisons](#witness-comparisons) are the same, a world that sees another being one that sees
it for any system: a comparison persists to every world below, and is traced back to the world
that started the one it is at. The axioms are those of R⁻ for boxed formulas of any systems,
with a comparison that holds provable in each system, and all of them hold in arithmetic, of
any systems that extend it.

That the rules are complete for the models is argued [as for one
system](#why-they-are-complete), with nothing in the argument that turns on the systems. That
the models are all there is to the arithmetic of comparisons between systems is not claimed:
for boxes alone that is Smoryński's theorem, for comparisons of one system Guaspari and
Solovay's, and for the two together there seems to be nothing published.

## Witness comparisons

`□A ≺ □B` says that `□A` is witnessed before `□B` is, and `□A ≼ □B` that `□A` is witnessed and
`□B` is not witnessed before it: in arithmetic, that there is a proof of `A` with no smaller
proof of `B`, or none as small. R⁻ is GL with Guaspari and Solovay's axioms for them (*Rosser
sentences*, 1979): a comparison that holds is provable, as a boxed formula that holds is, and
there are the order axioms, of which the one a proof most often needs is that true comes before
false,

    (□A ∧ ¬□B) → □A ≺ □B

### The rules

The tableau has these rules for them, where `c` is `□A ≺ □B` or `□A ≼ □B`, and `c̄` is its
converse, `□B ≼ □A` or `□B ≺ □A`:

    c, i   irj     ⟹  c, j                    persistence
    c, i           ⟹  □A, i                   the first is true
    ¬c, i          ⟹  ¬□A, i  |  c̄, i         a comparison that fails
    c, j   irj     ⟹  c ∨ ¬□B, i              where it started; i the world that started j

and a branch also closes on a circle of comparisons at a world, one of them strict:

    □A₁ ≺ □A₂, i   □A₂ ≼ □A₃, i   ...   □Aₙ ≼ □A₁, i        each ≼ or ≺

The third is how a comparison fails: `□A` is not witnessed, or it is, and then `□B` is witnessed
no later, or earlier, which is the converse comparison. So a comparison that fails is traded for
one that holds, and the rules need only say what it is for a comparison to hold. The converse,
and the disjunction of the fourth rule, are the formulas a tableau has that are not subformulas
of its sentence.

The fourth says where a comparison that holds came to hold. If `c` holds at `j` and not at the
world `i` that started `j`, then `□B` doesn't hold at `i`: had it held there, without `c`, the
converse of `c` would have held at `i`, by the third rule, and at `j`, since it persists. The
rule adds the disjunction as a line, for the rule for `∨` to split, and neither adds nor splits
it where the branch has settled it: where `c` is on the branch at `i` or at a world that sees
`i`, or `¬□B` at `i` or at a world `i` sees. The third rule likewise doesn't split where `¬□A`
is on the branch at `i` or at a world `i` sees, or `c̄` at `i` or at a world that sees `i`.

A circle is what no order satisfies: `≼` is a preorder of the boxed formulas that hold, and `≺`
is its strict part. `□A ≺ □A` is a circle, and so are `c` and `c̄`, but a circle can be any
length, `¬(□p ≺ □q ∧ □q ≺ □r ∧ □r ≺ □p)` being a theorem. The check is of the comparisons on
the branch at one world, as the edges of a graph of the boxed formulas they compare: it needs
no comparison that the other rules didn't put there.

### Why they are complete

A model of R⁻ is a finite tree-ordered model of GL in which the comparisons persist and order
the boxed formulas as Guaspari and Solovay's axioms say. De Jongh's *A simplification of a
completeness proof of Guaspari and Solovay* (1987), Lemma 2, spells that out, and with
persistence it comes to this: at each world the boxed formulas that hold there are totally
preordered; that order is the order they had at the world before, followed by the formulas that
came to hold at this world, in any order at all. So a model is a model of GL with, at each
world, a total preorder of the boxed formulas that first hold there, and a comparison holds at a
world as its two formulas came to hold on the way down to it: the first came to hold at an
earlier world than the second, or the second never did, or they came to hold at the same world,
and its order says so.

Take an open branch. At each world, the comparisons on the branch there have no circle, so
there is a total preorder of all boxed formulas that satisfies them: choose one for each world.
With the model of GL that the branch describes, in which a comparison is first read as a
sentence letter, they define a model of R⁻, comparisons within comparisons being settled from
the inside out. What is on the branch is true in it:

- `c, j`. Go up from `j` to the first world `k` on the way down that has `c`. By the fourth
  rule, the world that started `k` has `¬□B`, or a world it sees does, or `k` is the first
  world, so `□B` doesn't hold before `k`; by the second, `□A` holds at `k`. So `□A` came to hold
  before `□B` did, or both at `k`, where `c` is on the branch, and the order chosen for `k`
  satisfies it.
- `¬c, i`. By the third rule the branch has `¬□A` at `i` or at a world `i` sees, and `c` fails,
  or it has `c̄` at `i`, which is true by the case above, and `c` fails.

The comparisons of formulas outside the sentence are then as in de Jongh's extension lemma.
That the rules are sound is that each is a theorem of R⁻: the third is
`¬c ↔ ¬□A ∨ c̄`, and the fourth `◇c → c ∨ ¬□B`.

What the rules are worth is in the sizes. The Parikh sentence `Π ↔ □□Π ≺ □Π` is provably
provable, `⊡(Π ↔ □□Π ≺ □Π) → □Π`: the tableau here has 10 branches and some 70 lines, and the tableau
with just the axioms for persistence and true before false as premises, the comparison read as a
sentence letter, has 9,500 branches and 26,000 lines.

## Models

A model is a Lean term of the type `Tableau.Model`, a world and the worlds below it:

    { sees := [{ letters := ["p"], order := [["□q"], ["□p", "□r"]] }, {}] }
    { sees := [{ system := 1, letters := ["p"], sees := [{ system := 2 }] }] }

`letters` are the sentence letters that hold at the world; `sees` is the worlds just below it,
each such a term; and `order` is for the boxed formulas that first hold at the world, written as
in a sentence: those of a list are witnessed together, before those of the next list, and those
in no list after them all, together. A field that is left out is empty, so `{}` is a world where
no letter holds, with no world below, and that is a model: the one where `□p → p` fails.
`system` is the number of the [system](#several-systems) that the world is of, 0 if it is left
out: the worlds above see it for that system, so `□₁A` is about the worlds below that have
`system := 1`, and `□A` about those that have none. The second model above is the one where
`□₁p → □₁□₂p` fails. The system of the first world doesn't matter.

The tree is read as the transitive order it generates. A boxed formula holds at a world if its
formula holds at every world below it, so from the world where it first holds on down, and it
is witnessed there: after the boxed formulas that held already at the world above, which keep
their order, and among the others that first hold there as the world's order has it. `□A ≺ □B`
holds at a world if `□A` holds there and `□B` doesn't, or was witnessed after it, and `□A ≼ □B`
if `□A` holds there and `□B` doesn't, or wasn't witnessed before it. An order says nothing of a
boxed formula that doesn't first hold at its world, whatever is written there.

That is all a model of R⁻ is, [as above](#why-they-are-complete), so every term of the type
with worlds of one system is one, and one with worlds of several is a model of the axioms for
[several systems](#several-systems), and there is nothing to check of a model before asking what holds in it: a sentence that
doesn't hold at the first world of one is not a theorem of R⁻. A model can be written by hand,
then, and `Tableau.satisfied` asked whether it is a countermodel, where that is easier than
building the tableau, or the tableau is too large to build. What holds is worked out for all
the worlds at once, a formula after the formulas it is made of, so it takes time in proportion
to the size of the sentence, and to the square of the number of worlds.

The model of an open branch has the worlds of the branch, each below the world that started it,
and the letters that the branch has at a world hold there, and no others. For the order of a
world it takes the comparisons that the branch has there, and has each boxed formula witnessed
as early as they allow: after the first formula of each strict comparison it is the second of,
and no earlier than that of each other. Then it leaves out of an order what doesn't first hold
at its world, and leaves out the order where what is left is all witnessed together, since
the branch asks nothing more of that world than no order gives. So most worlds have no order,
and a model has one where it matters to the sentence.

## Models on a frame

`#eval Tableau.modelOn A m` prints a model of the sentence `A` on the frame of `m`, as a Lean
term, or nothing if the frame has none. The frame is the worlds of `m`, as they are below one
another: `m` is written as a model is, and what it has at a world is given of the model that
is looked for. Each of its `letters` is a sentence that is to hold at that world, `"p"` that
the letter does and `"¬p"` that it doesn't, or any other sentence; and its `order` is to be
that of the boxed formulas in it, those of a list no later than each other and before those of
the next, where they first hold there. A world with nothing written is left to the search.
The system of each world is the frame's: `{ sees := [{ system := 1 }, { system := 2 }] }` is a
frame of a world that sees one for system 1 and one for system 2.
`#eval Tableau.modelOn "◇(□p ≺ □q) ∧ ◇(□q ≺ □p)" { sees := [{}, {}] }` prints a model with
one order at one of the two worlds below and the other at the other, and on `{ sees := [{}] }`
it prints nothing. It takes what to print of the model, as `Tableau.model` does, and the time
it has, as `Tableau.decide` does: `(ms := 1000)` fails with `out of time` after a second.

No tableau is built, since there is no world to add. What is given is made to hold, each
sentence at its world, and then the sentence is made to hold at the first world, a formula at a
time, and what that comes down to is kept: the formulas made to hold, or
not, at each world, the letters among them, and what is asked of each world's order, that one
boxed formula is witnessed before another, or no later. `□A` is made to hold at a world by
making `A` hold at each world below, and to fail by making `A` fail at one of them, and hold
at those before it. A comparison is made to hold by its first formula holding where the second
doesn't, or by the two first holding at worlds on the way down, each pair of which is tried:
the first at a world above the second's, or both at one world, whose order is then asked to
have them as the comparison says. A boxed formula first holds at a world if it holds there and
not at the world above. A way of making a formula hold is given up if it has a formula hold
where it was made not to, or asks of an order what goes round in a circle through a `before`.

The ways that are tried of making a formula hold are such that no two can both be: `A ∨ B`
holds with `A`, or without `A` and with `B`. So no model is come to twice, and the search is
of every model that the frame has, so far as the sentence tells them apart: it finds one if
there is one. The orders of the model are those that were asked for, each with the formulas
asked to be no later than each other together. `Tableau.modelOn` then has `Model.satisfies`
work out that the sentence does hold in what was found, and fails if it doesn't.

It is a search with nothing to prune it but a formula that is to hold where it doesn't, so it
is quick on a frame of a few worlds and slow on more: a sentence of two programs that each
search for three proofs, with what is assumed of their orders, has its model on a frame of six
worlds found in most of a minute. What a search has made hold says nothing of the formulas
still to come, and a way that they rule out is given up only when they are come to. So what is
known of the model is worth giving: with the letters of each of those six worlds, holding or
not, the same model is found in a twentieth of a second, since a formula that has a letter
otherwise is given up where it does.

## Files

- `RTableau/Formula.lean`: formulas, their parser, and their LaTeX and Lean printers.
- `RTableau/Deadline.lean`: the deadline that a tableau is built and printed within.
- `RTableau/Model.lean`: models, what holds in one, and their LaTeX and Lean printers. It needs
  nothing of the tableaux.
- `RTableau/Tableau.lean`: lines, the tree a tableau builds, the rules, the procedure, the model of
  an open branch, and the `Tableau` a Lean file defines.
- `RTableau/Frame.lean`: the search for a model of a sentence on a given frame. It needs nothing
  of the tableaux either.
- `RTableau.lean`: the library, the five modules above.
- `Main.lean`: the executable `repl`, the REPL with the library linked in.
