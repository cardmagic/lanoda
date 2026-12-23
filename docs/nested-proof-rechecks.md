# Bounded nested proof rechecks

In a dependent application, a proof can itself use a previously checked
proof equality. For example, `k : F h₁ → q` can accept `x : F h₂` when
`F : p → Prop` and both `h₁` and `h₂` are proofs of `p`. Comparing `k x`
with another proof of `q` requires re-inferring `k x`. The previous strict-only
recheck rejected that valid argument.

The checker continues to require independent inference of both proof terms,
strict definitional equality of their inferred propositions, and checked
`Prop` sorts before applying proof irrelevance. A recheck may use typed
conversion at most four nested proof-recheck levels. At the cap, only strict
conversion succeeds. Recursive calls consume the remaining depth budget;
no in-progress comparison is accepted or used as evidence of its own typing.
The separate strict rechecks for checked recursor reduction/function domains
remain strict. Inference caches distinguish the nesting depth in addition to
the strict flag and context, so a warm shallow success cannot bypass the
strict base case. Fuel and other recursion guards remain in force.

The synthetic regression fixtures retain the genuine `Eq` prelude from the
existing `proof-proofIrrel.ndjson` export. They model the following theorem
(the fixtures themselves were constructed as NDJSON, not exported by Lean):

```lean
theorem nestedProofCheck (p : Prop) (h1 h2 : p)
    (F G : p → Prop) (x : F h2) (q : Prop)
    (k : F h1 → q) (y : q) : k x = y := rfl
```

The negative fixture changes only the domain of `x` to `G h2`, a distinct
proposition. The old checker rejected both; this checker accepts the positive
and rejects the negative. A second fixture pair changes `q` from `Prop` to
`Type` and uses `Eq` at the corresponding universe. Both statements type
check; the positive control compares `k x` with itself, while the negative
compares it with arbitrary data `y`. The latter is rejected at the final
value's lambda, after successful statement inference, rather than because of
an ill-formed application. The verifier must not apply proof irrelevance to
data merely because the argument to `k` is a proof.

Tests enter the valid original fixture with recheck depth 2 (accept), depth
3 (reject during nested re-inference, after the shallower statement has
populated the inference cache), and depth 4 (strict base, reject). This
exercises the recursive depth boundary rather than merely starting at the
cap. In a disposable mutation check, removing the cache-depth discriminator
made the depth-3 case incorrectly pass, so the regression specifically
catches bypassing that boundary with a shallower cached success. The tests
also confirm restoration of the dynamic nesting counter.

Two further synthetic fixture pairs exercise conversions inside proof re-inference, not just at the statement. The eta case uses a proof of `F (fun a => f a)` as an argument to a function expecting `F f`; the transport case uses a proof of `F (Eq.rec (motive := fun _ _ => α) a h)` as an argument expecting `F a` for `h : a = a`. Each positive concludes equality of proofs of `q : Prop`; each negative changes `q` to `Type` and supplies the same insufficient `rfl` for an arbitrary data equality. Both positives pass and the negatives fail at the final value. Disabling eta and equality-recursion conversion only during nested re-inference in a disposable mutation rejects both valid proofs. The depth test also separately infers the original theorem statement against the verified Eq/rfl prelude, confirming it passes at depth 3 but fails at depth 4.

## Real export evidence

The compact export's 99,848-record prefix previously stopped at source
record 69,647, `AbsoluteValue.funLike._proof_1`, after 686 dependency
theorems. Both pure and native modes rejected an exact-inverse-reindexed
17,043-record diagnostic dependency closure for that theorem with the same
mismatch and 73 dependency theorems completed. The closure SHA-256 is
`816ef31206388970bb7effcfe5873fee99d0122c9c97a48173486c0108013b37`.
The bounded nested-recheck change independently accepts the full closure in
both modes: 384 declarations, 74 theorems, zero axiom assumptions, 112,467
expressions, 953 levels and 767,362 fuel used. With 5,000,000 total fuel and
999,999 per-declaration cap, the complete trace is byte-identical across modes
(SHA-256 `693a99b10239f78fc9a2db7427a4971825c15114b3b6ce7ae76c173f362500c4`).
This is a targeted dependency check, not verification of the full Riemann
Hypothesis export.
