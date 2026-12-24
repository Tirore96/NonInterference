# NonInterference

Rocq mechanisation accompanying *Timing-Sensitive Non-Interference for Interrupt
Handling, Compositionally and Mechanically*. The development is axiom-free beyond
the two parameters fixing the security levels.

## Files

| File | Contents |
|---|---|
| [`theories/definitions.v`](theories/definitions.v) | Calculus, finite traces, `NI`, characterised equivalences |
| [`theories/theorems.v`](theories/theorems.v) | Composition theorems (Theorems 1 and 2) |
| [`theories/generic_model.v`](theories/generic_model.v) | Generic policy-parametric model |
| [`theories/concrete_system.v`](theories/concrete_system.v) | Concrete system and state-trace helpers |
| [`theories/model_immediate.v`](theories/model_immediate.v) | Immediate policy and traces |
| [`theories/model_sliced.v`](theories/model_sliced.v) | Sliced policy, slice invariant (Definition 13, Lemma 9), traces |
| [`theories/model_timer_unmasked.v`](theories/model_timer_unmasked.v) | Timer-unmasked variant and traces |
| [`theories/noninterference.v`](theories/noninterference.v) | Equivalences, Lemmas 5--7, Theorems 3, 4, and 8 |
| [`theories/adequacy.v`](theories/adequacy.v) | Equivalence with Rafnsson et al.'s coinductive definitions (`NI_paper`, `NI_lEquiv`) |

## Building

Requires Rocq 9.0.1, Mathematical Components 2.5.0, Hierarchy Builder 1.10.1,
`deriving` 0.2.2, and `paco` 4.2.3 (see [`_CoqProject`](_CoqProject)). From the
repository root:

```bash
rocq makefile -f _CoqProject -o Makefile
make
```
