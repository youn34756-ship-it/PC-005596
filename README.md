# PC-5596 · No velocity reversals in the exact longitudinal BLTP equation

For the prescribed uniform field and **every η ≥ 1**, the electrostatic rest history gives a unique global trajectory. Its signed physical velocity is strictly negative for all positive times and tends to −c. This proves more than the requested eventual weak sign. The result concerns the specific equation in the [Physics Commons problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5596).

[Read the analytic proof](submission/Proof.md) · [Lean statements](submission/Original.lean) · [Compiler output](check_output.txt) · [Work log](log.md)

Changing the lag variable to invariant distance makes the transformed history derivative equal to distance times the earlier momentum derivative. Rational Bessel bounds and two tail inequalities give a lower force bound of −6/125. This improves the assumed derivative threshold of 1/10 by 1/250, so no first contact is possible. A weighted contraction constructs the trajectory on the entire future half-line.

## Scope of the formal proof

- `BLTP.pc5596` proves existence and strict velocity sign with ε = 1. `BLTP.full` proves uniqueness, the physical derivative formula and the terminal velocity as well.
- `Solution` uses the dimensionless momentum equation from §1, a continuous rest history and the exact improper integral in lag time. `IntegralForce` specifies the primitive, its initial value and its limit. `Feedback.lean` realizes this specification by integration and `Unique.lean` proves the converse.
- `Series.lean` defines the regularized kernel directly by the integer-order Bessel series. `Change.lean` proves the change of variables for the integral. `Existence.lean` constructs a fixed point. The final statements have no assumed solution, derivative estimates, special-function bounds or limiting hypotheses.
- [MotionLaw](submission/Dimensional.lean) specifies the longitudinal momentum equation in physical time with the full improper integral. `BLTP.pc5596_physical` in [Original.lean](submission/Original.lean) proves the result in physical units. Both directions of the change of variables are checked. The stronger `BLTP.negative_mass` applies to every η ≥ 1.

## Reproduction

Use Lean 4.35.0 and the Mathlib revision pinned in [lakefile.toml](lakefile.toml). From the repository root, with Elan and Python 3 installed, run

```sh
lake update
lake exe cache get
lake build
python -I submission/verify.py
```

The local clean replay used the pinned dependency cache and compiled the 21 source files in an initially empty directory, in the order shown in [check_output.txt](check_output.txt). The Python calculation independently checks the rational constants with standard-library fractions. This is an expert-reviewed problem with no official checking program. Local compilation does not imply official acceptance.

## Source and provenance

The motivating fourth-order experiment is Figure 4 of [R. J. McGuigan and M. K.-H. Kiessling, arXiv:2506.08799](https://arxiv.org/abs/2506.08799). The proof uses the exact longitudinal equation as specified by Physics Commons. No conclusion is drawn about alternative self-force models.

Developed with OpenAI Codex (GPT-6), Lean, Mathlib, Python and SymPy. [Timestamped tool excerpts](trace/tools.jsonl) include exploratory computations, draft proofs, failed intermediate checks and fixes. The final files and clean replay supersede intermediate versions.

