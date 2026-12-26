# Relative soundness of the lanoda core

Status: partial. This folder does not prove that lanoda is sound.

## What Lean proves

`Lanoda.accepted_sound` is about a Lean model of the interpreted checker. If the
model accepts a list of declarations, each declaration has a typing derivation
in the theory of `Lanoda/Theory.lean`. The proof uses no `sorry`.

The model covers variables, universes, constants, applications, lambdas,
dependent function types, `let`, axioms, theorems, opaque values, and
definitions. It covers beta, delta, and zeta reduction. `Lanoda/Levels.lean`
proves that the comparison of universe levels is correct for all values of the
universe parameters.

## What is not proven

1. **The link to the lucash code.** A person wrote the model above from `src/`,
   and `Differential.lean` only tests that they agree. The link for the
   compiled kernel is in progress, see below.
2. **Eta and proof irrelevance.** `checked_defeq` in lanoda accepts them, and
   the model does not. Thus, lanoda can accept a declaration that the model
   rejects.
3. **Inductive types, recursors, quotients, and literals.** The full theory below has rules
   for projections. The model above does not.
4. **The relation to Lean's type theory.** The conversion rule here does not
   require that the new type is well formed. A proof that this theory is
   equivalent to the usual one needs confluence and subject reduction.
5. **The consistency of the theory.** This needs a model of the theory.
6. **The compiled kernel as a program.** The proofs below are about the source in `kernel/`. They are not about
   its compiler to Wasm (`compiler/`), the Wasm engine, the loader, or the workers with a number above 0.

## The full theory

`Lanoda/Full.lean` has a second theory with typed equality, eta, and proof
irrelevance. Its rules follow `IsDefEq` in Lean4Lean by Mario Carneiro (Apache 2.0).
Two things differ: typing and equality are separate forms of one judgement, and
`let` is a term of its own. No proof shows that the two theories are equivalent.
Delta, recursors, quotients, and literals are closed equations in `World.rules`. No file
gives these equations yet, so the theory is a frame for them.

Projections have their own rules in `Judge`: the type of a projection, equal projections of
equal terms, the value of a projection of a constructor, and eta for structures. `Shape`
describes a structure. It gives a closed type to each field, or no type when the theory does
not permit the projection. In Lean4Lean, the definition for projections (`TrProj`) is still
`sorry`, so a person must review these four rules with care. `Lawful` says that the shapes of the environment are correct.

`Lanoda/Meta.lean` proves the weakening and substitution lemmas. `contract_steps` in
`Lanoda/Shell/Typed.lean` shows that the beta reduction of the kernel keeps the type,
and that its result is equal. It has these conditions:

- The arguments have no open variables.
- `Sealed`: the terms of the environment have no open variables.
- `Injective`: equal function types have equal domains and equal codomains. This is
  an assumption about the theory. It is not proven here, and it is false when the
  environment has a rule that breaks it.

`Lanoda/Shell/Locals.lean` extends this to terms with local variables. `Sees` gives
the meaning of a kernel term in a context, and `Equal.contract` is the beta reduction
of the kernel. `Has.lam`, `Has.pi`, `Has.app`, `Has.letE`, `Has.sort`, `Has.free`, and
`Has.conv` are the typing rules in the form that `infer` uses: the kernel opens a
binder with a new local variable, and closes it later. These theorems are about kernel
terms.

The kernel numbers a new local variable from the free variables of the term, and not
from the depth of the context. Thus, `Sees` uses a scope that gives each number its
place in the context and its type. A term has a meaning only when each of its local
variables carries the type from the scope.

The interpreted checker model and `unfold_conv` still use the first theory.

## The link to the source of the compiled kernel

`scripts/lean-kernel.py` writes `kernel/*.lsh` as Lean data. It has its own reader. It stops when it finds a
kernel file or a function that it does not know. `Lanoda/Shell/Semantics.lean` gives that data a meaning, and
`Lanoda/Shell/Logic.lean` has the proof rules. These facts are proven about the
real source:

- `spend`: a run that goes on had fuel, and `spend` takes one unit.
- `make_level`, `level_successor`, `level_maximum`, `level_impredicative`,
  `distribute_level`, `spread_level`: the result has the value of the requested
  universe level, and each older level keeps its meaning.
- `instantiate_level`: the result has the value of the level after substitution.
- `split_level`, `level_at_most`: status 0 means that the left level is at most
  the right level plus the difference, for all values of the parameters.
- `equal_levels`: status 0 means that the two levels are equal for all values of
  the parameters. The proof includes the comparison cache. See
  `equal_levels_spec` in `Lanoda/Shell/LevelCompare.lean`.

- `make_pair`, `list_open`, `note_node`, `make_node`, `make_let`: the result is a
  node that holds the requested term. Its recorded facts about open variables,
  free variables and universe parameters are correct. Each older node keeps its
  term. The proof includes the hash tables.
- `instantiate_walk`, `instantiate_children`, `instantiate`,
  `instantiate_telescope`: the result is the term after substitution. The proof
  includes the cache. `Reads.fill` in `Lanoda/Shell/TermInst.lean` shows that this
  is the substitution of `Theory.lean`, for one closed value and for the terms
  that `Theory.lean` covers.
- `abstract_walk`, `abstract`, `bind_telescope`: the result has bound variables in
  place of the free variables of a context. `bind_telescope` also adds the binders.
- `instantiate_level_list`, `universe_walk`, `instantiate_universes`: the result is
  the term after universe substitution, up to equal values of the levels. The
  function removes the substitution before it returns.
- `level_never_zero`, `equal_level_lists`: status 0 means that the level is never
  zero, or that the levels in the two lists are equal, for all values.
- `make_projection`, `list_length`, `push`: the result is the requested term, the
  length, or the changed stack.

- `unwind`, `head_of`, `argument_count`, `rebuild`: the result is the head of a term,
  the number of its arguments, or the term that applies a head to the stack.
- `contract`: the result is the term after beta reduction with the values on the
  stack. `contract_conv` in `Lanoda/Shell/Spine.lean` shows that this term is equal
  to the first term in the theory of `Theory.lean`, when the values have no open
  variables.

- `visible`, `expect_level_count`, `scope_level`: a run that goes on had a constant
  that is already checked, the correct number of levels, or only declared universe
  parameters.
- `known_constant`, `constant_type`, `constant_value`: the result is the constant,
  or its type or value after universe substitution. The proof includes the cache.
- `unfoldable`, `unfold`: the result is the term after one delta step and the beta
  steps that follow. `unfold_conv` in `Lanoda/Shell/Unfold.lean` shows that it is
  equal to the first term in the theory of `Theory.lean`. This needs a store that
  agrees with the environment, and arguments that have no open variables.

- `find_representative`: the result is related to the given term by the relation of
  the union-find structure, when that relation is reflexive and transitive. No proof
  shows yet that `record_equal` joins only equal terms.
- `sort_of`, `single_level`, `arrow`, `variable`, `known_term`, `boolean_result`:
  the result is the requested term or list.
- `structure_like`, `is_true`, `is_constructor_application`: status 0 means that the
  tables of the kernel say so. No proof shows yet that the tables are correct.
- `same_spine_length`, `failed_before`, `remember`, `record_failure`: these functions
  change nothing, or only a cache of failures or a list of cache entries.

- `reduce_core`, `reduce_full`, `reduce_projection`, `select_field`, `expect_forall`,
  `infer_sort`, `infer_let`, and `infer_apply`, **on conditions**: see the next
  sections. They are not in the count below.

These are 59 of the 276 functions: 27 in the files after `arena.lsh`, and each
function in `kernel/arena.lsh`, except `release_pairs` and `release_nodes`. Those two functions remove temporary nodes, so
older nodes keep their terms only until a release.

The proofs assume correct stores, no active universe substitution at the start,
different names in each parameter list, and at most 2^61 units of fuel and 2^61
walks. `Lanoda/Shell/Example.lean` shows that the
empty stores are correct, and it runs the functions. No proof shows yet that each
caller in the kernel keeps these conditions.

### The conditional proof of the reductions

38 kernel functions call each other in a circle, so no proof of one of them stands
alone. `Lanoda/Shell/Reduce.lean` proves `reduce_core` and `reduce_full`, and
`Lanoda/Shell/Project.lean` proves `reduce_projection` and `select_field`, when the
functions that they call are correct. `reductions` then joins such proofs by induction
on the fuel: each function can use the others with less fuel. `Missing` states what is
left to prove:

- `reduce_recursor` and `reduce_natural` give an equal term.
- The tables of constructors agree with the rule for projections.
- The other functions of the circle, such as `infer` and `equal`, are correct.
  `Lanoda/Shell/Infer.lean` states the specification of these two, and the next section
  says which ones have a proof.

In `reductions_equal`, the result is equal to the first term in the theory of
`Full.lean`, in each context. The conditions are `Missing`, `Sealed`, `Injective`, terms
that have no open bound variables, and a value for each definition that agrees with the
theory. The proof includes the caches of reduced terms, the stack, and the limit on
the number of walks. `Locals.lean` gives no meaning to a string, so `reductions_equal`
says nothing about a term that contains one. No proof shows that
`Missing` is true, so this is not a proof that the reductions are correct.

### The conditional proof of the typing functions

`Lanoda/Shell/Infer.lean` states what `infer`, `infer_sort`, and `equal` must do. These
functions are proven when the functions that they call are correct:

- `Infer.lean`: `expect_forall`, `infer_sort`, `infer_let`, and `infer_apply`.
- `Binder.lean`: `infer_lambda` and `infer_forall`, with all their loops.
- `Judge.lean`: `infer`, with its two caches of types.

These proofs use an abstract typing relation, `Typing`. In `Link.lean`, `typing` proves
that the typed theory in `Full.lean` satisfies its rules. `checks` joins the typing
functions and the reductions by induction on the fuel.

The result is `infer_sound`. When the real function `infer` accepts a closed term with
the check on, the term has the type in the result, in the theory of `Full.lean`. The
theorem has these conditions, and no proof shows that they are true:

- `Unproven`: the functions `equal`, `infer_projection`, `string_type`,
  `known_constant` for a numeral, `reduce_recursor`, `reduce_natural`, and
  `string_constructor` are correct, and the tables of constructors are correct.
- `Tidy`, `Inv`, and `Defines`: the loader and the checks of a declaration make a correct
  state. For example, each constant that the kernel can see has its type in the theory.
- `Sealed`, `Injective`, `Unique`, and `Conservative`: properties of the theory. `Unique`
  says that two types of one term are equal. `Conservative` says that more local variables
  do not make more terms equal, and that equal terms have the same types.
  `Injective` and `Unique` are only about well-formed contexts, as in the usual theory. `Conservative`
  is only about the variables that the kernel can see.
- The term contains no string, because `Sees` gives it no meaning.

If one of these conditions is false, `infer_sound` says nothing.

### The meaning of `equal`

`equal` has a conditional proof. Its meaning in these theorems is `Alike` in
`Wide.lean`: the two terms are the same, or they are equal in some context.

The specification of `infer` has the condition `ready`. It says that some context gives the
term a meaning and, when `infer` does not check the term, a type. The specification of `equal`
has the condition `both`: one context gives a type to each of the two terms. The proofs of
`infer_let` and `infer_apply` show this condition for each call of `equal`.
`same_spine_length` is necessary for this condition in `equal_applications`, because it finds
that the two terms have the same number of arguments.

The kernel can find that two terms are equal through a third term. The third term can
contain a local variable that the current context does not have. Thus the meaning cannot
speak about the current context only. These facts are proven:

- `merge`: two well-formed contexts have a common extension. The proof uses `Judge.ren` in
  `Rename.lean`, which says that a renaming of the variables keeps each judgement.
- `Joined.trans`: equality in some context is transitive. It needs `Unique`.
- `Joined.at`: equality in some context gives equality in each context of the kernel where
  the two terms have types. It needs `Conservative`.
- `Judge.regular` in `Regular.lean`: the type of a term is a type, and the two sides of an
  equality have its type. It needs `Sealed` and `Lawful`. `Lawful` says that the types and
  the rules of the environment are correct.
- `Alike.app` and `Alike.proof` in `Same.lean`: equal functions with equal arguments are
  equal, and two proofs of equal propositions are equal.

`Classes.lean` proves `record_equal`, which joins the classes of equal terms, for this
meaning. `Proofs.lean` proves `is_proposition` and `proof_equal`, when the functions that they
call are correct. It needs `Comparing`, which says that the cache of compared universe levels
is correct, and that `propositionSort` is the universe of propositions.

`Arguments.lean` proves `equal_arguments` and `equal_applications`, and `Quick.lean` proves
`quick_equal`, also when the functions that they call are correct. `quick_equal` needs
`Classified`, which says that the classes of equal terms in the state are correct. The typed
theory satisfies the other rules that these proofs use (`typing_proof`, `typing_congruent`,
and `typing_classified`).

`Pairs.lean` proves `equal_binders`, when its calls of `equal` are correct. The kernel opens the
two bodies with one variable, which has the type from the left side. If the two bodies do not
use the variable, the kernel puts a universe on the stack in its place. The proof covers the two
cases. The typed theory satisfies the rules for binders (`typing_abstracts`), with the
conditions `Lawful` and `Conservative`.

`Eta.lean` proves `eta_equal`, and `Decide.lean` proves `decide_equal` and `equal`, when the
functions that they call are correct. The cache of terms that are not equal has no effect on
these proofs, because it can only make the kernel reject more.

`Delta.lean` proves `delta_equal` and `delta_step`, when the functions that they call are
correct. One unit of fuel pays for each pass of the loop. The kernel compares the arguments
of two uses of one constant before it unfolds them. That rule is correct because the kernel
also compares the universe levels of the constant.

`offset_equal` does not compare the universe levels of `Nat.zero` and `Nat.succ`. The proof
thus needs the condition that these two constants have no universe parameters. The proof
includes numerals: the predecessor of a numeral is the numeral that is one less.

`Units.lean` proves `unit_equal`, when the functions that it calls are correct. It needs
`HasUnits`: the theory says that two terms of a structure with no fields are equal. `Judge` has
no special rule for this. A theory can get it from one closed equation for each structure.
`unit_of_equation` proves this for a structure with no parameters.

`Records.lean` proves `equal_records` and `same_projection`, when the functions that they call
are correct. The type of a projection can contain the projected term. Thus `Equal` speaks only
about contexts that agree with the local variables and that are a part of a well-formed context.
`Conservative` moves the type of the projection back (`Steps.proj`).

`Structures.lean` proves `structure_eta_equal` for each structure whose fields all have a
projection, when the functions that it calls are correct.

`Fields.lean` proves `infer_projection`, with its three loops. For a structure such as `Exists`, the
kernel must reject a projection to data. The proof follows the two tests of the kernel: each earlier
field is a proof or does not occur in the later types, and the type of the last field is a
proposition. `HasHidden` is the condition that the theory permits exactly these projections.

A walk, such as a substitution, adds 1 to the cost of a state, and one unit of fuel pays for 2^32
walks. The specifications of `infer_projection` and `reduce_recursor` say that earlier fuel pays
for their walks. An older version said that these two functions never add to the cost. A run that
uses no fuel breaks that, so the older conditions were probably false. `string_type` has the older
form. It needs the new form when strings have a meaning.

`Recursor.lean` proves `reduce_recursor` when the functions that it calls are correct:

- `move_arguments`: the three loops at the end keep the arguments after the major premise, and
  they put the fields and then the arguments of the rule above them. A write past the end of the
  stack stops a run, so the new stack stays in its range.
- `apply_rule`: the kernel uses a rule only when the table gives that rule to the constructor.
  This proof does not use the cached family of the recursor.
- `family_of_recursor_spec`: the function gives the head of the type of the major premise.
  `Families` is the condition that the cache of families is correct before a run.
- `Computes`: the condition that the tables of recursors agree with the relation between terms.
  The typed theory has no rules for recursors yet, so `Computes` is a condition and not a theorem.

`Major.lean` proves `singleton_major` and `structure_major`, when the functions that they call are
correct. These functions put a constructor in place of the major premise of a recursor:

- `singleton_major` is for a proposition with one constructor and no fields, such as `Eq`. The
  proof uses proof irrelevance. `HasSingles` is the condition that such a family contains only
  propositions, and that its constructor accepts the parameters of the type.
- `structure_major` is for a structure whose fields all have a projection. The proof uses eta for
  structures. For a structure such as `Exists`, `structure_major_stop` proves that the function stops
  at the test for `propositionSort`.

Each specification of a reduction says that some context gives the term a type (`able` in
`Setting`). The relation `Equal` speaks only about contexts that give the first term a type. Without
this condition, the proofs could not use `infer` and `equal` in a reduction.

`Quotient.lean` proves `reduce_quotient`. `Quotients` is the condition that the relation between
terms has the rules for quotients.

`Writes.lean` proves a general fact: a run changes only the arrays and the counters that its group
of functions can write. Lean computes the check of the group. `Constructor.lean` uses it for
`natural_constructor`, and `Literals.lean` uses it for `string_constructor`. The proof about strings
shows only that the state stays correct, because the theory gives no meaning to a string.

### The arithmetic of the kernel

`Numerals.lean` gives a meaning to a stored numeral: a list of limbs of 30 bits, with the lowest limb
first. `Numerals` says that the tables of numerals are correct. The file proves these functions from
the source, without other conditions on the functions that they call:

- `small_natural`, `natural_limb`, and `intern_work` (with `trim_work` and `hash_work`).
- `natural_compare`, `natural_add`, `natural_subtract`, `natural_multiply`, and `natural_power`.

`Division.lean` proves `natural_divide`, `natural_remainder`, and `natural_common_divisor`, with
`divide_small`, `divide_step`, and `divide_large`. `divide_step` calculates one limb of a long division.
It makes a guess, subtracts, and adds the divisor again if the guess was one too large. Division by
zero gives the quotient 0 and the remainder `x`, as in Lean.

Each function keeps the old numerals and the correct tables. If it ends, its result has the correct
value. The proofs of `natural_multiply`, `natural_power`, and the division need a value of `fuel` from
0 to `2^62`.

`Counts.lean` also says that one number has only one stored numeral (`Numeral.unique`). The kernel
needs this fact, because `binary_natural` compares two numerals by their index. The proof of
`intern_work` shows that the hash chains keep the fact.

### The meaning of numerals

Each term for a numeral holds its value `n`. In the theory, the literal `n` is a constant. `Numbering`
in `Numbering.lean` is the condition that connects the literals to the constructors:

- Each literal has the type `Nat`.
- The literal 0 is equal to `Nat.zero`.
- The literal `n + 1` is equal to `Nat.succ` of the literal `n`.

`Calculate.lean` proves `reduce_natural`, with `natural_value`, `binary_natural`, `accelerated`, and
`proven`. The result is the numeral that the operation gives, or `true` or `false`. The file has 11
operations, such as addition, division, and power.

`Calculates` is the condition for these operations. The definition of an operation, applied to two
literals, must be equal in the theory to the literal of the result. The kernel checks equations for the
operations when it reads their definitions (`kernel/primitive.lsh`). For the division, the remainder,
the common divisor, and the shift to the right, the kernel requires proven theorems. These theorems
give an equality that has a proof. The condition needs an equality by the rules of the theory, and
that is a stronger fact. No proof connects these checks to `Calculates` yet.

### The present main theorem

`checker_sound` in `Sound.lean` is `infer_sound` without the condition that `equal` is
correct. It has these conditions, and no proof shows that they are true:

- `HasSingles`: the theory has the facts about a proposition with one constructor and no fields.
- `Numbering` and `Calculates`: the theory has the equations for the literals and for the
  operations on them, and the tables of names agree with the theory.
- `Computes` and `Quotients`: the tables of recursors and the cache of their families are correct,
  and the relation has the rules for `Quot.lift` and `Quot.ind`.
- `prompt`, a part of `Open`: for a type whose head is a structure such as `Exists`, `infer` and
  `reduce_full` give the node `propositionSort` (`PromptSpec`). Without this fact, the kernel could
  miss a proposition and then permit a projection to data. The general form of this fact is false:
  a recursor on `Acc` with a variable as its proof can be equal to `Prop` in the theory, and
  `reduce_full` does not find that.
- `structures`, a part of `Open`: `structure_eta_equal` is correct for a constructor such as
  `Exists.intro` (`HiddenSpec`). `proof_equal` handles a proposition before this function runs. No
  proof uses that fact yet. The type of the other term can have any form, so `prompt` is not enough.
- `HasHidden`: each family with one constructor and no indices has a shape in the theory, and the
  theory permits the projections that the two tests of `infer_projection` permit.
- `HasRecords`: the tables of constructors agree with the shapes in the theory, a structure has
  at most 2^28 fields, a type of the family has all its parameters, a full application of a
  constructor has the type of its family, and the type of a projection comes from the type of the constructor.
- `Projects`, a part of `Open`: the tables of constructors agree with the theory. A projection
  of a constructor reduces to its field. This had no content before the theory had projections.
- `HasUnits`: the theory has the unit rule for the structures with no fields.
- `Tidy`, `Inv`, `Defines`, and `Maintains`: the loader and the checks of a declaration make a
  correct state. `Maintains` says that the classes of equal terms and the cache of compared
  universe levels are correct. It also says that each of the constructors `true`, `Nat.zero`,
  and `Nat.succ` has only one name, and that the last two have no universe parameters.
- `Sealed`, `Injective`, `Unique`, `Conservative`, and `Lawful`: properties of the theory.
- The term contains no string.

### From a term to a declaration

`Declaration.lean` proves `check_value`, `activate_levels`, and `check_declaration` for a definition, a
theorem, and an opaque value. The result is `declaration_sound`. When the real function
`check_declaration` ends for such a declaration, the theory gives these facts (`Accepted`):

- The type of the declaration has a universe, and the value has that type.
- The type of a theorem is a proposition.
- No universe parameter occurs two times.

`declaration_sound` has all conditions of `checker_sound`, and these conditions about the state:

- The names, the type, and the value of the declaration are in the tables.
- No universe parameter has the mark of this declaration before the run.
- The state is correct after the first assignments of `check_declaration`. This includes the level `oneLevel`
  and the table `knownName`, which `Naming` describes.
- No entry in `knownName` is negative.

`Certify.lean` proves `certify_theorem`. The kernel has five theorem names that it uses for fast calculation
with numbers, such as `n % k + k * (n / k) = n`. For these names, the kernel builds the statement that the
theorem must have, and compares it with the type of the theorem. `statement` gives the five statements.
`Certified` is the result: the type of the theorem is equal to the statement in the theory. After a theorem
or an opaque value, the state of the kernel is correct too.

`World.define` adds a definition to the theory. `Judge.define` proves that each old judgment stays true.
`Sealed.define` proves that the theory stays sealed. `defined` proves that the new constant has its
type and is equal to its value. No proof shows that the other properties of the theory stay true, or
that the kernel state agrees with the larger theory. Thus no theorem joins the declarations of a file.

`Release.lean`, `Keep.lean`, and `Turn.lean` are about the step from one declaration to the next. The kernel
calls `check_declaration`, and then `release`, which clears the caches and removes the temporary terms.

`Keep.lean` proves a general fact. An invariant holds after each function that `check_declaration` can call,
when it holds after the few functions that write its arrays. Lean computes that the other functions do not
write them. The file uses this fact for all of these functions, also for the functions for axioms, quotients,
inductive types, and certificates. `sturdy_keep` in `Turn.lean` joins the invariants:

- No function changes a level, a term, a pair, or a numeral from an earlier declaration.
- Each term with an entry in a cache is in the list that `release` clears.
- Each hash chain contains only entries with its own hash, and the newest entry comes first.

`turn_sound` is the result. When the state is `Rested` before a declaration, the state after `release` is
`Rested` again, and each permanent term keeps its meaning. `blank_rested` shows that a state without terms
is `Rested`. `turn_sound` has one condition: the store of universe levels is correct after
`check_declaration`. It does not say that the declaration is correct. For that, see `declaration_sound`.

`declaration_turn` joins both theorems, and it does not need the condition about universe levels. It is for a
theorem, an opaque value, and each definition that does not have one of the known operation names, such as
`Nat.add`.

`Operate.lean` proves `certify_operation` and the functions that it calls. For a known operation, the kernel
checks some equations, such as `n + 0 = n` and `n + succ m = succ (n + m)`. `equations` gives them.
`Arithmetic.lean` proves that both sides of each equation have a type in the theory. `definition_turn` is the
result for each definition, also for one with a known operation name. The constant has the required type and
satisfies the equations (`Satisfied`), and the state after `release` is ready for the next declaration.

The kernel can use the new constant when it checks the equations. Thus `definition_turn` has the conditions of
`checker_correct` two times (`Trusted`): for the theory before the definition, and for the theory with it. It
also has these conditions:

- The state agrees with the larger theory when `certify_operation` starts (`enter`).
- The constants in the equations, such as `Nat.zero`, have their usual types in the theory (`Furnished`).

`Primitive.lean` proves `check_axiom` and `check_quotient`. The kernel permits only three axioms
(propositional extensionality, choice, and `Quot.sound`) and four quotient constants (`Quot`, `Quot.mk`,
`Quot.lift`, and `Quot.ind`). `axiomType` and `quotientType` give the exact type of each one. `primitive_turn` is
the result: the type of the declaration is exactly this type, it has a universe in the theory, and the state
after `release` is ready for the next declaration. A person must compare the seven types with Lean.

The declarations of inductive types have only these parts with a proof:

- `Pinned.lean` proves `pin_inductive`. When the kernel accepts `Nat`, `Bool`, `Eq`, `Iff`, `Nonempty`, or
  `Nat.le`, the type of the family and the type of each constructor are exactly the ones in `standard`.
- `Occurs.lean` proves `occurs`, the test in the positivity check. It gives 0 only when the term contains a
  constant of the current declaration. `Term.Mentions` does not look into the type of a free variable.
- `Groups.lean` proves the small functions `family_prefix`, `result_has_index`, `apply_stack`, and
  `parameter_levels`.
- `Opening.lean` proves `push_local`, and one loop of `check_family_type`. For the first family of a group,
  that loop opens exactly `parameterCount` binders, and it puts one variable on the stack for each binder.

- `Fresh.lean` proves that a reduction adds no variables. When a context with only the variables below `L`
  gives a type to a term, that context also covers the reduced term (`Limited.step`). With this fact, the
  file proves the loop of `check_family_type` that opens the indices. Each index gets a new variable.
- `Family.lean` proves `check_family_type` for the first family of a group. The type of the family has
  `parameterCount` parameters, then the declared number of indices, and then a universe.
- `Sharing.lean` proves `check_family_type` for a later family. Each parameter has a type that is equal to
  the type of the same parameter of the first family, and the two universes are equal.
- `Header.lean` proves `check_constructor_header`. The constructor belongs to the family, its metadata is
  correct, and its type starts with the parameters of the group.

- `Positive.lean` proves `open_recursive_field`, the positivity check for one field. When it accepts a
  recursive field, no domain of the type of the field mentions the group.
- `Match.lean` proves `match_family`. The type of a recursive field ends in a family of the table with the
  declared number of parameters and indices, and no index mentions the group.
- `Register.lean` proves `register_group`, which adds the families of an earlier declaration to the table
  for a nested type.
- `Recursive.lean` joins these three theorems. Its conditions include that the two terms that `equal`
  compares have a type in one context, and that earlier declarations have small counts of parameters and
  indices. No file proves these conditions yet.

- `Member.lean` proves `peel_parameters` and `instantiate_family_member`. The kernel puts the levels and
  the parameters of a family into the type of a constructor.
- `Members.lean` proves `check_constructor_fields`. Each field has a type in a universe that is not larger
  than the universe of the family, or the family is a proposition. Each field is positive or has no
  recursive occurrence. The number of fields is correct, and the result is the family itself.

- `Eliminate.lean` proves `eliminates_to_sorts` and `open_fields`. When the kernel lets a family eliminate
  into each universe, one of these is true: the universe of the family is never zero, the family has no
  constructor, or it has one constructor and each field is a proposition or an index of the result.

- `Motive.lean` proves `apply_indices`, `open_indices`, `open_nested_indices` and `push_motive`. The type of
  a motive is a function of the indices and of the major premise into the universe of the recursor. The
  indices of a nested family do not mention the group.

- `Rule.lean` proves `same_rule`. When the kernel accepts a recursor rule, the rule has the same form as
  the rule that the kernel builds, and the domains of the functions are equal terms.

- `Recname.lean` proves `expect_recursor_name` and `assign_recursor`. A recursor has the name `rec` below its
  family, or `rec_1`, `rec_2`, and so on for the nested families. Its result type starts with the motive of
  that family, and no other recursor has the same place.

- `Rectype.lean` proves `check_recursor_type`. The type of a recursor has a type, and it is equal to the type
  that the kernel builds from the parameters, the motives, the minor premises, the indices, and the major
  premise. The numbers in the declaration of the recursor are correct.

- `Hypothesis.lean` proves `push_hypothesis` and `recursive_value` under the condition `ReopenSpec`. The
  condition says that `open_recursive_field` adds no family to the table while the kernel builds the
  recursors. The kernel has no check for this. The condition is about each term that fits the
  context. Thus it is false when the file has an earlier type with parameters, such as `List`: a term with a
  new nested family makes the kernel add that family. For such a file, the theorems that need `ReopenSpec`
  say nothing. When each earlier family has no parameters, `reopen_lone` in `Occurrence.lean` proves `ReopenSpec`.

- `Minor.lean` proves `push_minor`, and `Checkrule.lean` proves `check_rule`. Both need the condition
  `ReopenSpec`. The minor premise has the fields and one hypothesis for each recursive field. The value of a
  rule applies the minor premise to the fields and to one recursive call for each recursive field.

- `Rules.lean` proves `check_recursor_rules` under the condition `ReopenSpec`. Each constructor of the family
  has a rule, and `check_rule` accepts it. `Recursors.lean` proves the four loops of
  `check_recursors`: the motives, the minor premises, the types of the recursors, and the rules. The loops for
  the minor premises and the rules need `ReopenSpec`. `Joinrec.lean` joins the loops.
  `check_recursors_step` is the result for the whole function. `Restart.lean` has the facts about the new
  start state of each loop. The theorem has these conditions: the kernel state agrees with the theory when
  the universe parameter becomes active (`enter`) and when the recursors become visible (`visible`), and the
  conditions of each loop hold (`families`, `makers`, `types`, and `rules`). `Accepted.lean` proves them for a group after a
  file whose earlier families have no parameters.

- `Group.lean` proves seven loops of `check_inductive`: the names of the families, their types, the table of
  families, the headers of the constructors, the three flags, and the two loops that give exactly one
  recursor to each family. `Expand.lean` proves the loop for the fields of the
  constructors. `Expanded` is the history of this loop, because a nested type can add families to the table
  while the loop runs. The loop ends in one of two ways: the table has at most `F` families, or it is
  `Crowded`.
- `Crowd.lean` proves that no function makes the table of families smaller while the kernel checks a group.
  `check_inductive` rejects a group when the number of recursors is not the number of families. Thus it
  rejects a crowded table. The limits are now about the file: at most `F` recursors, and at most `M`
  constructors for each family, with `F * (M + 1) + M ≤ 65535`.

- `Stage.lean` is about a new stage, in which more constants of the group become visible. The invariant and
  the definitions stay correct if no constant of the group has a value (`Valueless`), and if the larger
  theory accepts the state (`good`) and keeps the reductions that the state uses (`Carried`). It also proves the step
  that makes a universe parameter active.
- `Inductive.lean` joins the loops. `check_inductive_step` is the result for the whole function. Its
  conditions `sites`, `makers` and `later` say that the types in the file are correct in the larger contexts
  and that the group is below the limits. `enter1` and `later` say that the larger
  theory accepts the state and keeps its reductions when the families and the constructors become visible. `finish` is the condition for
  `check_recursors`.
- `Complete.lean` joins `check_inductive_step` and `check_recursors_step`. In `check_inductive_complete`,
  the condition `ready` replaces `finish`. `RecursorsReady` lists what it needs. This list includes
  `ReopenSpec`, which is false for a file with an earlier type such as `List`.
- `Whole.lean` proves `check_group`. When it calls `check_inductive`, each constructor of the declaration is
  in a family of the group. `check_group_complete` joins `check_group`, `check_inductive`, and
  `pin_inductive`. It keeps the conditions of `check_inductive_complete`, and `pinned` says that the table
  of known names is correct after the group.
- `Enlarge.lean` defines a larger theory with one more constant that has a type and no value
  (`World.declare`). A larger theory keeps each judgment (`Judge.larger`) and stays sealed.
  `equal_not_kept` proves that it does not keep `Equal` for all terms. Thus `Carried` is only about the
  terms in the state. `Transfer.lean` proves
  `Carried`. No file proves `good` for the larger theory yet.
- `Phase.lean` proves facts about one run in phases. A run always has the same result, so each phase uses the
  same run again from the start, with one theory for all stages. `Runs.next` lets the facts of one phase
  justify the theory of the next phase. With one theory, `Carried` is always true (`Carried.refl`).
  `types_phase` proves that the types of the families are correct, in the theory without the group.
  `fields_phase` proves that the types of the constructors are correct, in the theory with the families.
  These two phases do not need `ReopenSpec`. `Gate.lean` has the phase before the recursors. `Accepted.lean`
  has the phase for the whole call.
- `Universe.lean` adds a declaration to the theory. `Judge.inst` keeps a judgment when levels replace its
  universe parameters, and `Judge.vary` says that equal levels give equal terms. With them, `Founded.define`
  proves that an accepted definition, theorem, or opaque value keeps the theory `Sealed`, `Lawful`, and
  `Tame` (each declaration uses only its own universe parameters). `Founded.declare` does the same for a
  constant without a value. The condition `Projective` about structures stays open, but a theory without
  structures has it. No proof shows yet that `Injective`, `Unique`, and `Conservative` hold for the new
  theory, or that the state of the kernel agrees with it.
- `Like` now says that the new levels use only universe parameters of the old levels (`Tight`). The proofs of
  the level functions show this for the generated code. The old form permitted other parameters. With it,
  `Defines` was false for each visible definition whose value has a sort or universe arguments, and `Declares`
  was false for such types. Thus the theorems said nothing about files with such constants.
- `Levelwise.lean` proves the new form of both conditions for each constant of a lawful theory.
- `Plain.lean` is about definitional theories: only definitions, theorems, and opaque values. For the states
  in `Plain`, all conditions about the kernel state in `checker_sound` are true (`plain_infer`).
- `Constancy.lean` proves that no function under `check_declaration` writes the constant tables, and that the
  marks in `activeLevel` and `unfoldStamp` never belong to a later declaration.
- `File.lean` is about one turn of the job loop for a definitional file. `definitional_turn` says: when
  `check_declaration` and `release` end, the theory accepts the declaration, and the tables are correct
  (`Filed`) for the next declaration and the larger theory.
- `Chain.lean` is about a whole definitional file. `whole_file_sound` says: when each declaration passes, each
  constant of the resulting theory has a value of its type. It assumes `Regularity` (`Injective`, `Unique`, and
  `Conservative`) for the theories in `Assembled`, the state before the first declaration (`Filed`), the facts from
  the loader (`Pending`), and a limit for the walk counter in each turn. `Passes` describes the job loop. The
  semantics cannot run `work_jobs`, because `next_job` is a host function. Files with axioms, inductive types,
  numerals, or quotients are not in this class.
- `Dawn.lean` is a file with one definition. `dawn_passes` runs both functions on it, and `dawn_sound` applies
  the theorem. Thus the assumptions about the state and the loader can be true together.
- `Families.lean` applies the first phase of `check_inductive` to the state after a definitional file.
  `families_sound` says: when `check_declaration` accepts a group, the type of each family is a type, and the
  theory with the families is sealed, lawful, and tame. It also assumes `Regularity`. It says nothing about the
  constructors and the recursors. An earlier form of `TypeSite` assumed that the type of a family already had a
  type, which is a part of the result. That condition is gone: the proof now uses the check of the kernel.
- `Headers.lean` is about the constructors. `makers_sound` says: when `check_declaration` accepts a group, the type of
  each constructor is a type in the theory with the families, and the theory with the families and the constructors is
  ready for the next check. It does not say that the constructors are positive or that their universes are small
  enough. No family can be a structure (one constructor and no indices): the kernel uses the rules for structures
  before it checks the constructor, and the theory of this phase does not have them.
- `Strict.lean`, `Occurrence.lean`, and `Positivity.lean` are about the fields of the constructors. `fields_sound`
  says: when `check_declaration` accepts a group, each field of each constructor is strictly positive (`Strict`),
  the universe of each field is at most the universe of the family, or the family is a proposition, and each
  constructor makes a term of its own family (`Shapely`). The theorem is only for a group whose earlier
  families have no parameters (`Lone`). Thus it does not include nested families. It assumes `Regularity` and the facts from
  the loader. It does not say that the recursors are correct.
- `Gate.lean` is about the step from the constructors to `check_recursors`, also only when each earlier family has no
  parameters. `group_later` proves the condition `later` of `check_inductive_complete`: the theory with the constructors
  accepts the state of the next stage, the recursors have the facts for their names, and the test for the elimination
  can run. `gate_sound` says: when `check_declaration` accepts a group, it was at the start of `check_recursors` in a
  state that agrees with this theory (`GateKnown`). The group can eliminate into each universe only when `Large` is
  true. It does not say that the recursors are correct.
- `gate_sound` has two lists of universe parameters. The list `us` has the parameters of the group, and `vs` has all
  parameters that the theory permits. When a group eliminates into each universe, `check_recursors` makes one more
  parameter active. With only the list `us`, the condition `enter` of `RecursorsReady` was false for such a group.
  `Judge.widen` keeps each judgment when more parameters are permitted.
- `Ready.lean` proves the first conditions of `RecursorsReady` (`group_ready`): `universes`, `total`, `enter`,
  `families`, and `makers`, which includes `ReopenSpec`. It is only for a group whose earlier families have no parameters.
- `Motivic.lean`, `Rectyped.lean`, `Premise.lean`, `Heading.lean`, and `Types.lean` prove the condition `types` for the
  same groups (`group_types`). The motives, the induction hypotheses, and the minor premises have types in the theory.
  The type that the kernel builds for each recursor is a type in the theory. The proof assumes facts from the loader
  about the recursors (`RecursorsStated`), and it assumes `Injective`, `Unique`, and `Conservative`.
- `Judge.swaps` proves that a judgment stays true when equal types replace the types of the context.
- `Visible.lean` proves the condition `visible` for the same groups (`group_visible`). `recursors_typed` runs
  `check_recursors` up to the point where the recursors become visible. It says that all recursors have the same
  universe parameters, that these include the parameters of the group, and that the type of each recursor is a type in the theory. Thus
  the theory can get the recursors as constants (`recursors_theory`). `group_recursors_ready` proves all
  conditions of `RecursorsReady` when `rules` is given. The proof assumes facts from the loader (`RecursorsKept`). The file must have
  one recursor for each family.
- In the theory of `recursors_theory`, the recursors have types, but no computation rules. This is correct for the
  declaration of the group, because the kernel does not reduce a recursor of the current declaration (`Visible`). The next declaration needs the
  theory with the computation rules (`group_computes`).
- `Drafted` is `Filed` without the condition that each constant is usual (`Usual`) or a recursor of an earlier declaration. It permits recursors of the current declaration.
- `Ruling.lean` proves the condition `rules` for the same groups (`group_rules`). The value that the kernel builds for each rule
  is a closed term. The kernel compares two values only after it infers a type for each of them. The proof assumes facts from the
  loader (`RulesKept`): each rule in the file has a closed value with at most `2 ^ 32` functions.
- `Accepted.lean` joins all conditions (`group_accepted`). When `check_declaration` accepts a group whose earlier families have no parameters, the type
  of each recursor and the value of each rule agree with the terms that the kernel builds from the families and the constructors
  (`GroupAccepted`). The theorem assumes `Regularity` and the facts from the loader. It does not say that the
  computation rules are correct in the theory, because the theory does not have these rules yet.
- `Computed.lean` is the first part of the work on the computation rules. A theory stays correct when it gets closed rules
  whose two sides have the same type (`Definitional.computes`). Two terms with the same type in a context make such a rule
  (`evenly_of`). No proof says yet that the recursor rules of a group have this property.
- `Separate` in `Computed.lean` is a new assumption about the theory. Types of two families are equal only when the families are the same, their levels are equal, and the
  arguments are equal, and such a type is not a function type. `Injective` says this only for function types. The kernel reduces the type of a
  recursive field one time for the minor premise and one time for the rule. The proof uses `Separate` to connect the two
  results. It is necessary also for the indices when a recursor gets an application of a constructor. No theorem about a run of the kernel uses it yet.
- `Folded.lean` proves the theory part of a recursive call. `Positive.unfold` says that the type of a recursive field is equal to the
  product that the kernel opened. `call_fits` says that a recursive call has the type of its induction hypothesis, although the kernel opened the type of
  the field two times. The next step is to apply it to `Calls` and `Premises`. That step must also show that the kernel finds
  the same recursive fields both times.
- `Arrows.lean` has the parts for that step. `absent_apart` says that the kernel cannot find a recursive field in one place and a field without
  the group in the other place, when the types are equal. It uses a new assumption about the theory (`Present`): a type with a family as its result is
  not equal to a type that does not use the family, when no rule computes the family or has it in its result. `field_opens` gives the
  family, the indices, and the type of the field applied to the opened variables. `Tracks.spine` gives the type of a recursor with its
  indices and its major premise. `arrows_apply` gives the type of a minor premise after its hypotheses get arguments.
- `Hypotheses.lean` joins these parts. `premises_open` gives the types of all hypotheses that the kernel built for a minor premise (`Premises`).
  `calls_fill` says that the recursive calls that the kernel built for the rule (`Calls`) have exactly these types. `value_fits` says that the
  value of the rule has the type that the minor premise gives. These theorems have conditions about the context, the motives, and the recursors
  (`Household`, `Resumes`). No proof says yet that the conditions are true when the kernel accepts a group.
- `Rooted.lean` has the first proofs of these conditions. `Assembled.rooted` and `Rooted.fresh` say that no computation rule starts from a new name
  or has one in its result. `resumes` says that a recursor with the shared arguments has the type that `calls_fill` needs, when its type in the
  file agrees with the type that the kernel builds. No theorem applies these results to `group_accepted` yet.
- `Twofold.lean` has the main theorem about a recursor rule. `fields_lay` says that the fields of a constructor have equal types in the rule and in
  the minor premise, although the kernel gives them different numbers. `rule_evenly` says that the two sides of the rule are closed terms with the
  same type. The right side is exactly the term that the kernel builds (`ruleValue`). The theorem uses the relations `Binders`, `Premises`, and
  `Calls` from the proofs about the kernel code. It assumes `Regularity`, `Separate`, and `Present`.
- `Evened.lean` applies this to the kernel run. `group_computes` says: when `check_declaration` accepts a group whose earlier families have no parameters, each
  constructor has a rule with two sides of the same type, and the theory with all these rules is `Definitional`. The right side is the
  value in the file. `agreed_same` says that this value is equal in the theory to the value that the kernel builds. `group_rows` and `Row` say that the
  tables have these rules at the places where the kernel looks for them.
- `Feeding.lean` has the reduction of a recursor with a constructor. `Reducible` lists what the theory must know about the recursor and the constructor.
  `Reducible.reduce` says that the term and its reduct are equal in the theory. The kernel ignores the parameters and the levels of the constructor, so the
  proof needs `Separate` to say that equal family types have equal levels.
- `Reducing.lean` has `Grounded`: the same facts, but in the empty context and for the declared universe parameters. `Grounded.reducible` gives them for each
  context and for all levels.
- `Contexts.lean` changes judgments in a context of the kernel into closed functions and closed product types. `maker_general` gives the closed type of a
  constructor, and `grounded_of` gives `Grounded`.
- `Grounds.lean` has `rule_evenly`: the rule that the kernel builds is correct, and it gives `Grounded`.
- `Contracts.lean` has the result for the kernel code. `group_contracts` says: when `check_declaration` accepts a group whose earlier families have no parameters, the
  theory with the new rules is correct, and in this theory each recursor of the group with a constructor is equal to its reduct. `Sized` says that the
  lengths of the argument lists are the numbers in the arrays of the kernel. `Contracts` assumes `Separate`, `Injective`, and `Unique` for the theory with
  the rules. The theorem does not cover reserved names. The loader gives `Nat` and `List` such names, so these two types are not in this class.
- `Cases.lean` has `Eliminators`, the strict condition for the rules of new recursors. There is one rule for each constructor of a recursor. The left side is
  the recursor with the constructor (`Grounded`). The right side is equal to the minor premise applied to the fields and to recursive calls on the fields
  (`Recurses`). The fields are strictly positive (`GroupStrict`), and the elimination is permitted (`Case.Permitted`). `Assembled` has a constructor `recur`
  for such rules. Thus `Regularity`, `Separate`, and `Present` are now assumptions about theories with recursor rules too, and this makes them stronger.
  `Eliminators` does not say that the indices of a recursive call are free of the new recursors.
- `Collected.lean` has `group_eliminators`: when `check_declaration` accepts a group whose earlier families have no parameters, its rules satisfy `Eliminators`. Thus the
  theory with the rules is a theory of `Assembled`.
- `Backed.lean` is about recursors from earlier declarations. `Backed` says that a rule in the tables is a rule of the theory. `Backed.reduces` says that the
  reduction of the kernel with such a rule gives an equal term. `Plain`, `Drafted`, and `Filed` now have these facts (`ruled`). Before this change, they
  permitted no earlier recursor, so `plain_computes` said nothing about recursors. An earlier recursor for a proposition with one constructor and no fields
  is still not permitted (`singled`): the kernel has a special rule for it (`singleton_major`).
- `Firing` says that each recursor rule of a theory reduces a recursor with a constructor. `Regularity` has it as a field, because the files before
  `Contracts.lean` need it. It is not a new assumption: `Basis.firing` proves it from `Separate`, `Injective`, and `Unique` for each theory in `Assembled`.
  `Basis` has these three properties and `Conservative`. But `Basis` needs `Separate` for all lists of universe names, and not only for the names of one group.
- `Kept.lean` has `group_backed`: after the kernel accepts a group, each rule that the kernel can find for a recursor of the group is a rule of the new
  theory. `RulesKept` has a new fact from the loader: the index of a constructor is not negative.
- `Permits.lean` has the proofs about the elimination. The kernel test `eliminates_to_sorts` opens the fields one time, and the rule opens them again.
  `fields_seen` connects the two. `Unrolls.sorting` and `sorting_spine` give the universe of a family with its indices. `group_evenly` uses them to
  prove `Passable`, and `group_eliminators` changes it to `Case.Permitted`.
- The list `fixedNames` now has the tables with the names (`nameText`, `textStart`, `textLength`, `textBytes`). Without
  them, the condition `later` was false for each group with a recursor, because it included states with other names.
  Thus `check_inductive_complete` and `check_group_complete` said nothing about such groups.
- `Noon.lean` is a state with a family that has two constructors and one recursor. One constructor has a recursive
  field. All conditions of `fields_sound`, `gate_sound`, and `recursors_theory` are true for it. The name of the recursor is empty and its
  type is `Prop`, so the state is not an example of an accepted group. All conditions of `group_accepted` are also true for it, but its
  recursor has no rules, so `RulesKept` has no content there.
- `Assembled` in `Chain.lean` lists the theories that accepted declarations build. `Regularity` is now an assumption
  about these theories only. The old assumption was about each theory in `Definitional`. Such a theory can have two
  rules that make different function types equal, so the old assumption is false, and with it `whole_file_sound` said
  nothing. No Lean proof shows that the old form is false.
- `Definitional` and `Plain` now permit families that are not structures, and their constructors. `Usual` is the
  condition for each constant.
- `Dusk.lean` is a state with one inductive family. All conditions of `families_sound` are true for it. The state
  has no recursor, so it is not an example of an accepted group.
- The kernel permits only the axioms `propext`, `Classical.choice`, and `Quot.sound`. Their types need the
  inductive types `Eq`, `Iff`, or `Nonempty`. Thus a theorem about axioms needs inductive types first.
- `Bare.lean` and `Stock.lean` are examples. `seed` is a state without constants, and `stock` is a state with
  one visible definition. All conditions about the state are true for both, `infer` runs on both, and its
  result is correct. `Compute.lean` has a form of the semantics that Lean can compute.
- The conditions `HasUnits`, `HasRecords`, `HasSingles`, and `HasHidden` are only about well-formed contexts.
  `HasHidden.shape` is only about constants of the theory. Without these limits, a type that the kernel has
  not checked yet can make a condition false.
- `Transfer.lean` proves `Carried` for a larger theory (`Carried.larger`). The invariant now says that each
  saved term has a type (`R.able`), and `Equal.larger` keeps the equalities of such terms. The conditions are
  `Sealed`, `Conservative`, and `Strengthens` for the larger theory, and `Covers`. `Strengthens` is a new
  assumption about the theory: a term that has a type in a longer context has a type in the shorter context.
  `unscoped_conservative` shows why `Conservative` is only about the variables of the scope. Without this
  limit, the assumption is false for each consistent theory, so a theorem that needs it says nothing.
  `Covers` says that the theory has a constant for each visible definition of the state.

These theorems have conditions. `infer_sort`, `equal`, and `reduce_full` must be correct, the kernel must
start with the correct counts and stack, and the walks and the fuel must stay below a limit.
`check_inductive` makes the counts and the stack correct. The limits stay conditions.

No theorem without conditions says that an accepted inductive type is correct. `script_sound` has the conditions in the next section.

The specifications of `string_equal`, `string_type`, and `string_constructor` hold only because the
theory gives no meaning to strings. They need new proofs when the theory has rules for strings.

The other kernel functions have no proof yet. A person must trust the script,
the semantics, the compiler to Wasm, and the Wasm engine.

Run `python3 scripts/lean-kernel.py --check` to find a difference between the
source and the Lean data.

## A file with definitions and simple inductive types

`script_sound` in `Lanoda/Shell/Script.lean` joins the results. It is about a file with definitions, theorems, opaque values, and
groups of inductive types. When the kernel accepts each declaration, there is a theory with exactly the constants of the file. Each type in it is
a type, and each value has its type. Only accepted definitions, constants with correct types, and the rules of strictly positive recursors
build this theory (`Assembled`).

- `Grouping.lean` has one turn of the job loop for a group (`group_turn`). After `release`, the state is ready for the next declaration
  and for the theory with the new rules. `check_turn` in `File.lean` is the part that is the same for each kind of declaration.
- `Files.lean` has the theorem for a file, with the facts from the loader at each state (`Proceeds`).
- `Script.lean` needs the facts from the loader only at the state before the first declaration. The kernel does not write the tables of the
  loader (`steadyNames`), so the facts stay true.
- `Start.lean` proves that `start_worker` for worker 0 keeps these facts (`start_worker_step`, `Filed.region`). `worker_sound` is the
  theorem for a file that worker 0 checks. Its conditions are about the state after the loader.
- `Lone` said before that no earlier declaration has a family. It now says that each earlier family has no parameters. A nested family needs a
  parameter that contains the group, so the kernel adds no nested family (`Lone.quiet`).
- `Zenith.lean` is an example with three declarations: a group, a definition that uses it, and a second group that uses the first one. Each
  recursor has two rules, and one of them contains a recursive call. The Lean kernel computes `start_worker` and the three accepted runs. `zenith_sound` shows that all conditions
  about the state and the loader can be true together.

The theorem does not include:

- a file with an earlier family that has parameters, such as `List` or `Eq`, before another group
- structures (one constructor and no indices), and recursors with the `k` flag, such as the recursor of `Eq`
- the reserved names of the loader, such as `Nat`, `List`, and `String`, and numerals and strings
- axioms and quotients

It has these assumptions:

- `Basis` and `Present` for each theory in `Assembled`. They are properties of the type theory. No proof of them is here.
- The state after the loader is correct (`Filed` and `Startable`), and the tables have the facts in `Script`. No proof says that the loader makes them true.
- The walk counter and the fuel stay below a limit in each turn (`Loops`).

`Assembled` does not say that the theory is consistent. The theorem says only what kind of theory the kernel accepted.

### The limit for the workers

`start_worker` in `kernel/machine.lsh` gives each worker its own part of the tables. Worker 0 has no gap between the terms of the loader
and its own terms. Each other worker has a gap of unused entries. The conditions `Core.facts`, `Numerals`, and `Store.fresh` do not permit such a gap. `renew_worker`
starts a worker again from the loaded state after many cached results, and the proofs do not include it. Thus the theorems are about a
run with worker 0 and without a renewal. This is a limit of the proofs. It is not an error in the kernel.

## Run

```sh
cd soundness
lake build
mkdir -p /tmp/lanoda-cases
lake env lean --run Differential.lean /tmp/lanoda-cases 400 20261224
```

Each file name contains the verdict of the model, `accept` or `reject`. Run
`lucash bin/lanoda.lsh FILE` on each file and compare the exit status.
